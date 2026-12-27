package egglog

import (
	"errors"
	"fmt"
	"slices"
)

const speculativeFileIDBase FileID = 1 << 31

// Sentinel errors for fail-closed Optimistic Equality Saturation lifecycle transitions.
var (
	ErrNilSpeculativeEpoch         = errors.New("egglog: nil speculative epoch")
	ErrSpeculativeWrongEngine      = errors.New("egglog: speculative epoch belongs to a different engine")
	ErrSpeculativeAlreadyCommitted = errors.New("egglog: speculative epoch already committed")
	ErrSpeculativeAlreadyRolled    = errors.New("egglog: speculative epoch already rolled back")
	ErrSpeculativeInvalidTerm      = errors.New("egglog: invalid or uninterned term in speculative assertion")
	ErrSpeculativeInvalidFact      = errors.New("egglog: invalid fact arity or term in speculative assertion")
	ErrSpeculativeInvalidLattice   = errors.New("egglog: invalid lattice ID or target in speculative assertion")
)

// SpeculativeState identifies the lifecycle state of a SpeculativeEpoch.
type SpeculativeState uint8

const (
	SpeculativeActive SpeculativeState = iota
	SpeculativeCommitted
	SpeculativeRolledBack
)

// String returns a human-readable label for SpeculativeState.
func (s SpeculativeState) String() string {
	switch s {
	case SpeculativeActive:
		return "active"
	case SpeculativeCommitted:
		return "committed"
	case SpeculativeRolledBack:
		return "rolled_back"
	default:
		return "unknown"
	}
}

// SpeculativeStats exposes operational counters for Optimistic Equality Saturation.
type SpeculativeStats struct {
	Begins             uint64
	Commits            uint64
	Rollbacks          uint64
	ZeroResatCommits   uint64
	SpeculativeMerges  uint64
	SpeculativeAsserts uint64
	FailedTransitions  uint64
}

// SpeculativeEpoch represents an isolated optimistic equality saturation epoch layered on top
// of DRed-CC v2 decremental deletion.
//
// Justifications added within a SpeculativeEpoch carry a unique non-zero epoch tag:
//   - CommitSpeculative promotes surviving derivations to permanent base provenance in O(1)
//     amortized work with ZERO re-saturation.
//   - RollbackSpeculative invokes DRed decremental retraction to erase only justifications
//     belonging to this epoch while preserving all base-justified (and sibling-speculative)
//     equivalences, exact Rank-MSF connectivity, and exact incremental extraction costs.
//   - All invalid lifecycle transitions (double rollback, double commit, rollback after commit,
//     commit after rollback, or mutating a closed epoch) fail closed with an explicit error
//     and zero state corruption.
type SpeculativeEpoch struct {
	eng      *Engine
	id       uint64
	fid      FileID
	state    SpeculativeState
	norm     *normFile
	termSet  map[RawID]struct{}
	unionSet map[UnionPair]struct{}
	factSet  map[FactKey]struct{}
	latSet   map[LatticeContrib]struct{}
	attrSet  map[NodeAttr]struct{}
}

// ID returns the unique non-zero monotonic epoch tag assigned to this SpeculativeEpoch.
func (sp *SpeculativeEpoch) ID() uint64 {
	if sp == nil {
		return 0
	}
	return sp.id
}

// State returns the current lifecycle state (active, committed, or rolled_back).
func (sp *SpeculativeEpoch) State() SpeculativeState {
	if sp == nil {
		return SpeculativeRolledBack
	}
	return sp.state
}

// IsActive reports whether the SpeculativeEpoch is currently open for assertions/commit/rollback.
func (sp *SpeculativeEpoch) IsActive() bool {
	return sp != nil && sp.state == SpeculativeActive
}

// Snapshot returns a defensive copy of all speculative base assertions recorded in this epoch.
func (sp *SpeculativeEpoch) Snapshot() FileSnapshot {
	if sp == nil || sp.norm == nil {
		return FileSnapshot{}
	}
	return FileSnapshot{
		Terms:    append([]RawID(nil), sp.norm.terms...),
		Unions:   append([]UnionPair(nil), sp.norm.unions...),
		Facts:    append([]FactKey(nil), sp.norm.facts...),
		Lattices: append([]LatticeContrib(nil), sp.norm.lattices...),
		Attrs:    append([]NodeAttr(nil), sp.norm.attrs...),
	}
}

// Merge speculatively asserts base equality a == b (activating a, b, and their subterm closures
// if not already active) tagged with this SpeculativeEpoch, and incrementally saturates.
func (sp *SpeculativeEpoch) Merge(a, b RawID) error {
	if sp == nil {
		return ErrNilSpeculativeEpoch
	}
	return sp.eng.SpeculativeMerge(sp, a, b)
}

// AssertTerms speculatively activates one or more interned terms (and their subterm closures)
// tagged with this SpeculativeEpoch.
func (sp *SpeculativeEpoch) AssertTerms(terms ...RawID) error {
	if sp == nil {
		return ErrNilSpeculativeEpoch
	}
	return sp.eng.SpeculativeApply(sp, FileSnapshot{Terms: terms})
}

// AssertFact speculatively asserts a relational Datalog fact tagged with this SpeculativeEpoch.
func (sp *SpeculativeEpoch) AssertFact(f FactKey) error {
	if sp == nil {
		return ErrNilSpeculativeEpoch
	}
	return sp.eng.SpeculativeApply(sp, FileSnapshot{Facts: []FactKey{f}})
}

// AssertLattice speculatively asserts a monotone join-semilattice contribution tagged with
// this SpeculativeEpoch.
func (sp *SpeculativeEpoch) AssertLattice(lc LatticeContrib) error {
	if sp == nil {
		return ErrNilSpeculativeEpoch
	}
	return sp.eng.SpeculativeApply(sp, FileSnapshot{Lattices: []LatticeContrib{lc}})
}

// AssertAttr speculatively asserts an immutable term attribute tagged with this SpeculativeEpoch.
func (sp *SpeculativeEpoch) AssertAttr(attr NodeAttr) error {
	if sp == nil {
		return ErrNilSpeculativeEpoch
	}
	return sp.eng.SpeculativeApply(sp, FileSnapshot{Attrs: []NodeAttr{attr}})
}

// Apply speculatively applies a coalesced batch of terms, unions, facts, lattices, and attributes
// under this SpeculativeEpoch's tag in a single incremental saturation pass.
func (sp *SpeculativeEpoch) Apply(snap FileSnapshot) error {
	if sp == nil {
		return ErrNilSpeculativeEpoch
	}
	return sp.eng.SpeculativeApply(sp, snap)
}

// Commit promotes all surviving derivations of this SpeculativeEpoch to permanent base provenance
// with zero re-saturation. Fails closed if already committed or rolled back.
func (sp *SpeculativeEpoch) Commit() error {
	if sp == nil {
		return ErrNilSpeculativeEpoch
	}
	return sp.eng.CommitSpeculative(sp)
}

// Rollback invokes DRed decremental retraction to erase all justifications owned solely by this
// SpeculativeEpoch while preserving all base-justified (and surviving sibling-epoch) equivalences,
// exact Rank-MSF connectivity, and exact MSF extraction costs. Fails closed on double rollback
// or rollback after commit.
func (sp *SpeculativeEpoch) Rollback() error {
	if sp == nil {
		return ErrNilSpeculativeEpoch
	}
	return sp.eng.RollbackSpeculative(sp)
}

// BeginSpeculative opens a new isolated SpeculativeEpoch with a fresh monotonic epoch tag.
// Multiple speculative epochs may be nested or interleaved concurrently.
func (e *Engine) BeginSpeculative() *SpeculativeEpoch {
	e.nextSpecEpoch++
	id := e.nextSpecEpoch
	if e.nextSpecFileID < speculativeFileIDBase {
		e.nextSpecFileID = speculativeFileIDBase
	}
	fid := e.nextSpecFileID
	for {
		if _, exists := e.files[fid]; !exists {
			break
		}
		fid++
		if fid < speculativeFileIDBase {
			fid = speculativeFileIDBase
		}
	}
	e.nextSpecFileID = fid + 1

	sp := &SpeculativeEpoch{
		eng:      e,
		id:       id,
		fid:      fid,
		state:    SpeculativeActive,
		norm:     &normFile{},
		termSet:  make(map[RawID]struct{}),
		unionSet: make(map[UnionPair]struct{}),
		factSet:  make(map[FactKey]struct{}),
		latSet:   make(map[LatticeContrib]struct{}),
		attrSet:  make(map[NodeAttr]struct{}),
	}
	if e.activeSpecEpochs == nil {
		e.activeSpecEpochs = make(map[uint64]*SpeculativeEpoch)
	}
	e.activeSpecEpochs[id] = sp
	e.specStats.Begins++
	return sp
}

func (e *Engine) validateSpeculativeEpoch(sp *SpeculativeEpoch) error {
	if sp == nil {
		e.specStats.FailedTransitions++
		return ErrNilSpeculativeEpoch
	}
	if sp.eng != e {
		e.specStats.FailedTransitions++
		return ErrSpeculativeWrongEngine
	}
	switch sp.state {
	case SpeculativeActive:
		return nil
	case SpeculativeCommitted:
		e.specStats.FailedTransitions++
		return fmt.Errorf("%w: epoch %d", ErrSpeculativeAlreadyCommitted, sp.id)
	case SpeculativeRolledBack:
		e.specStats.FailedTransitions++
		return fmt.Errorf("%w: epoch %d", ErrSpeculativeAlreadyRolled, sp.id)
	default:
		e.specStats.FailedTransitions++
		return fmt.Errorf("egglog: corrupt speculative epoch %d state %d", sp.id, sp.state)
	}
}

func (e *Engine) isValidInternedTerm(id RawID) bool {
	return id != InvalidRaw && int(id) < len(e.terms)
}

func (e *Engine) validateSpeculativeSnapshot(snap FileSnapshot) error {
	for _, t := range snap.Terms {
		if !e.isValidInternedTerm(t) {
			return fmt.Errorf("%w: term %d", ErrSpeculativeInvalidTerm, t)
		}
	}
	for _, u := range snap.Unions {
		if !e.isValidInternedTerm(u.A) || !e.isValidInternedTerm(u.B) {
			return fmt.Errorf("%w: union (%d, %d)", ErrSpeculativeInvalidTerm, u.A, u.B)
		}
	}
	for _, f := range snap.Facts {
		if f.Arity > MaxTermArity {
			return fmt.Errorf("%w: fact rel=%d arity=%d > %d", ErrSpeculativeInvalidFact, f.Rel, f.Arity, MaxTermArity)
		}
		for i := uint8(0); i < f.Arity; i++ {
			if !e.isValidInternedTerm(f.Args[i]) {
				return fmt.Errorf("%w: fact rel=%d arg[%d]=%d", ErrSpeculativeInvalidTerm, f.Rel, i, f.Args[i])
			}
		}
	}
	for _, lc := range snap.Lattices {
		if lc.Lat >= MaxLattices {
			return fmt.Errorf("%w: lat=%d >= %d", ErrSpeculativeInvalidLattice, lc.Lat, MaxLattices)
		}
		if !e.isValidInternedTerm(lc.Target) {
			return fmt.Errorf("%w: lattice target %d", ErrSpeculativeInvalidTerm, lc.Target)
		}
	}
	for _, a := range snap.Attrs {
		if !e.isValidInternedTerm(a.Term) {
			return fmt.Errorf("%w: attr term %d", ErrSpeculativeInvalidTerm, a.Term)
		}
	}
	return nil
}

// SpeculativeMerge speculatively merges a and b under epoch sp and incrementally saturates.
func (e *Engine) SpeculativeMerge(sp *SpeculativeEpoch, a, b RawID) error {
	if err := e.validateSpeculativeEpoch(sp); err != nil {
		return err
	}
	if !e.isValidInternedTerm(a) || !e.isValidInternedTerm(b) {
		e.specStats.FailedTransitions++
		return fmt.Errorf("%w: union (%d, %d)", ErrSpeculativeInvalidTerm, a, b)
	}
	e.specStats.SpeculativeMerges++
	return e.applySpeculativeDelta(sp, FileSnapshot{
		Unions: []UnionPair{{A: a, B: b}},
	})
}

// SpeculativeApply applies a batch of speculative assertions under epoch sp in a single
// incremental DRed-CC saturation pass.
func (e *Engine) SpeculativeApply(sp *SpeculativeEpoch, snap FileSnapshot) error {
	if err := e.validateSpeculativeEpoch(sp); err != nil {
		return err
	}
	if err := e.validateSpeculativeSnapshot(snap); err != nil {
		e.specStats.FailedTransitions++
		return err
	}
	return e.applySpeculativeDelta(sp, snap)
}

func (e *Engine) addSpecTermClosure(sp *SpeculativeEpoch, t RawID, addedTerms *[]RawID) {
	if _, seen := sp.termSet[t]; seen {
		return
	}
	sp.termSet[t] = struct{}{}
	sp.norm.terms = append(sp.norm.terms, t)
	e.ensureTermSlots(t)
	oldC := e.baseTermCount[t]
	e.baseTermCount[t] = oldC + 1
	if oldC == 0 {
		*addedTerms = append(*addedTerms, t)
	}
	tk := e.terms[t]
	for i := uint8(0); i < tk.Arity; i++ {
		e.addSpecTermClosure(sp, tk.Children[i], addedTerms)
	}
}

func (e *Engine) applySpeculativeDelta(sp *SpeculativeEpoch, snap FileSnapshot) error {
	e.specStats.SpeculativeAsserts++

	var addedTerms []RawID
	var addedUnions []UnionPair
	var addedFacts []FactKey
	var addedLats []LatticeContrib
	var addedAttrs []NodeAttr

	for _, t := range snap.Terms {
		e.addSpecTermClosure(sp, t, &addedTerms)
	}
	for _, u := range snap.Unions {
		e.addSpecTermClosure(sp, u.A, &addedTerms)
		e.addSpecTermClosure(sp, u.B, &addedTerms)
		if u.A == u.B {
			continue
		}
		p := canonicalUnionPair(u.A, u.B)
		if _, dup := sp.unionSet[p]; dup {
			continue
		}
		sp.unionSet[p] = struct{}{}
		sp.norm.unions = append(sp.norm.unions, p)
		oldC := e.baseUnionCount[p]
		e.baseUnionCount[p] = oldC + 1
		if oldC == 0 {
			addedUnions = append(addedUnions, p)
		}
	}
	for _, f := range snap.Facts {
		for i := uint8(0); i < f.Arity; i++ {
			e.addSpecTermClosure(sp, f.Args[i], &addedTerms)
		}
		if _, dup := sp.factSet[f]; dup {
			continue
		}
		sp.factSet[f] = struct{}{}
		sp.norm.facts = append(sp.norm.facts, f)
		oldC := e.baseFactCount[f]
		e.baseFactCount[f] = oldC + 1
		if oldC == 0 {
			addedFacts = append(addedFacts, f)
		}
	}
	for _, lc := range snap.Lattices {
		if lc.Bits == 0 {
			continue
		}
		e.addSpecTermClosure(sp, lc.Target, &addedTerms)
		if _, dup := sp.latSet[lc]; dup {
			continue
		}
		sp.latSet[lc] = struct{}{}
		sp.norm.lattices = append(sp.norm.lattices, lc)
		oldC := e.baseLatCount[lc]
		e.baseLatCount[lc] = oldC + 1
		if oldC == 0 {
			addedLats = append(addedLats, lc)
		}
	}
	for _, a := range snap.Attrs {
		e.addSpecTermClosure(sp, a.Term, &addedTerms)
		if _, dup := sp.attrSet[a]; dup {
			continue
		}
		sp.attrSet[a] = struct{}{}
		sp.norm.attrs = append(sp.norm.attrs, a)
		oldC := e.baseAttrCount[a]
		e.baseAttrCount[a] = oldC + 1
		if oldC == 0 {
			addedAttrs = append(addedAttrs, a)
		}
	}

	if len(sp.norm.terms) > 0 || len(sp.norm.unions) > 0 || len(sp.norm.facts) > 0 ||
		len(sp.norm.lattices) > 0 || len(sp.norm.attrs) > 0 {
		e.files[sp.fid] = sp.norm
	}

	hasAdds := len(addedTerms) > 0 || len(addedUnions) > 0 || len(addedFacts) > 0 ||
		len(addedLats) > 0 || len(addedAttrs) > 0
	if !hasAdds {
		return nil
	}

	e.stats.TotalApplies++
	e.stats.LastAffectedNodes = 0
	e.epoch++
	for _, u := range addedUnions {
		e.baseUnionEpoch[u] = e.epoch
	}
	if len(addedTerms) > 1 {
		slices.Sort(addedTerms)
	}

	prevSpec := e.currentSpecEpoch
	e.currentSpecEpoch = sp.id
	defer func() {
		e.currentSpecEpoch = prevSpec
	}()

	e.runPhase2B(addedTerms, addedUnions, addedFacts, addedLats, addedAttrs)
	e.saturatePhase3()
	return nil
}

// CommitSpeculative promotes a valid active SpeculativeEpoch to permanent base provenance
// with ZERO re-saturation. Fails closed if sp is nil, owned by another Engine, already committed,
// or already rolled back.
func (e *Engine) CommitSpeculative(sp *SpeculativeEpoch) error {
	if err := e.validateSpeculativeEpoch(sp); err != nil {
		return err
	}
	sp.state = SpeculativeCommitted
	delete(e.activeSpecEpochs, sp.id)

	// Any surviving base union justified by this committed epoch is now base-justified (tag 0),
	// even if its edge was originally allocated during an interleaved still-active sibling epoch.
	for _, u := range sp.norm.unions {
		if eid, ok := e.baseUnionEdge[u]; ok && int(eid) < len(e.forest.edges) {
			e.forest.edges[eid].specEpoch = 0
		}
	}

	e.specStats.Commits++
	e.specStats.ZeroResatCommits++
	return nil
}

// RollbackSpeculative erases all justifications tagged with sp via DRed decremental deletion
// while preserving all base-justified (and surviving sibling-epoch) equivalences, exact Rank-MSF
// connectivity, and exact incremental extraction costs.
// Fails closed on double rollback, rollback after commit, nil epoch, or wrong engine.
func (e *Engine) RollbackSpeculative(sp *SpeculativeEpoch) error {
	if err := e.validateSpeculativeEpoch(sp); err != nil {
		return err
	}
	sp.state = SpeculativeRolledBack
	delete(e.activeSpecEpochs, sp.id)
	e.specStats.Rollbacks++

	if _, present := e.files[sp.fid]; present {
		e.ApplyFileEdits([]FileID{sp.fid}, nil)
		// Refresh speculative epoch tag for any union from sp that survived because another
		// active speculative epoch (and no committed/base file) still justifies it.
		for _, u := range sp.norm.unions {
			e.refreshBaseUnionSpecTag(u)
		}
	}
	return nil
}

func (e *Engine) effectiveSpecEpoch(tag uint64) uint64 {
	if tag == 0 {
		return 0
	}
	if _, active := e.activeSpecEpochs[tag]; active {
		return tag
	}
	return 0
}

func (e *Engine) refreshBaseUnionSpecTag(u UnionPair) {
	eid, ok := e.baseUnionEdge[u]
	if !ok || int(eid) >= len(e.forest.edges) {
		return
	}
	total := e.baseUnionCount[u]
	if total <= 0 {
		return
	}
	specOwners := 0
	var lowestActive uint64
	for id, sp := range e.activeSpecEpochs {
		if _, has := sp.unionSet[u]; has {
			specOwners++
			if lowestActive == 0 || id < lowestActive {
				lowestActive = id
			}
		}
	}
	if total > specOwners {
		// Supported by at least one committed/base file.
		e.forest.edges[eid].specEpoch = 0
	} else {
		e.forest.edges[eid].specEpoch = lowestActive
	}
}

func (e *Engine) retagActiveSpeculativeEdges() {
	if len(e.activeSpecEpochs) == 0 {
		return
	}
	for _, sp := range e.activeSpecEpochs {
		for _, u := range sp.norm.unions {
			e.refreshBaseUnionSpecTag(u)
		}
	}
}

// ActiveSpeculativeEpochs returns the sorted list of currently active SpeculativeEpoch IDs.
func (e *Engine) ActiveSpeculativeEpochs() []uint64 {
	if len(e.activeSpecEpochs) == 0 {
		return nil
	}
	ids := make([]uint64, 0, len(e.activeSpecEpochs))
	for id := range e.activeSpecEpochs {
		ids = append(ids, id)
	}
	slices.Sort(ids)
	return ids
}

// SpeculativeStats returns a snapshot of the Engine's optimistic equality saturation counters.
func (e *Engine) SpeculativeStats() SpeculativeStats {
	return e.specStats
}

// EdgeSpeculativeEpoch returns the active speculative epoch tag of live edge eid, or 0 if the
// edge is base-justified, committed, or no longer alive.
func (e *Engine) EdgeSpeculativeEpoch(eid EdgeID) uint64 {
	if int(eid) >= len(e.forest.edges) {
		return 0
	}
	er := &e.forest.edges[eid]
	if !er.alive || er.suspended {
		return 0
	}
	return e.effectiveSpecEpoch(er.specEpoch)
}

// DerivSpeculativeEpoch returns the active speculative epoch tag of live derivation did, or 0
// if the derivation is base-justified, committed, or no longer alive.
func (e *Engine) DerivSpeculativeEpoch(did DerivID) uint64 {
	if int(did) >= len(e.derivs) {
		return 0
	}
	d := &e.derivs[did]
	if !d.alive {
		return 0
	}
	return e.effectiveSpecEpoch(d.specEpoch)
}
