package egglog

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
)

// LeanEmitOptions customizes standalone Init-only Lean 4 proof emission.
type LeanEmitOptions struct {
	Namespace       string   // default: "DredEgglogProof"
	TheoremName     string   // default: "decremental_eq_proof"
	RetractedAxioms []string // optional audit comments listing retracted axioms excluded from hypotheses
	PrintAxioms     bool     // default true when EmitPrintAxioms is nil; set SuppressPrintAxioms to disable
	SuppressAxioms  bool
	PureInit437     bool // emit strict Pure-Init Lean 4.37.0 proof (<= {propext}, 0 Classical.choice, 0 sorry, 0 Mathlib)
}

// LeanVerifyResult captures the exit status, raw output, and parsed axiom audit from running `lean`.
type LeanVerifyResult struct {
	LeanPath   string
	ExitCode   int
	Stdout     string
	Stderr     string
	AxiomLines []string
	Axioms     []string
	HasSorryAx bool
}

type opArityKey struct {
	op    OpID
	arity uint8
}

func sanitizeLeanComment(s string) string {
	s = strings.ReplaceAll(s, "\r", " ")
	s = strings.ReplaceAll(s, "\n", " ")
	s = strings.ReplaceAll(s, "/-", "/ -")
	s = strings.ReplaceAll(s, "-/", "- /")
	return s
}

var leanReservedKeywords = map[string]struct{}{
	"abbrev": {}, "admit": {}, "apply": {}, "attribute": {}, "axiom": {},
	"by": {}, "calc": {}, "catch": {}, "class": {}, "constant": {},
	"decide": {}, "def": {}, "deriving": {}, "do": {}, "elab": {},
	"else": {}, "end": {}, "exact": {}, "example": {}, "false": {},
	"finally": {}, "for": {}, "from": {}, "fun": {}, "have": {},
	"if": {}, "import": {}, "in": {}, "inductive": {}, "instance": {},
	"lemma": {}, "let": {}, "macro": {}, "match": {}, "mutual": {},
	"namespace": {}, "native_decide": {}, "noncomputable": {}, "opaque": {}, "open": {},
	"partial": {}, "private": {}, "Prop": {}, "protected": {}, "rec": {},
	"return": {}, "rw": {}, "section": {}, "set_option": {}, "show": {},
	"simp": {}, "sorry": {}, "Sort": {}, "structure": {}, "suffices": {},
	"syntax": {}, "then": {}, "theorem": {}, "true": {}, "try": {},
	"Type": {}, "universe": {}, "unsafe": {}, "variable": {}, "where": {},
	"while": {}, "with": {},
}

func validateLeanIdentSegment(s string) error {
	if len(s) == 0 || len(s) > 128 {
		return fmt.Errorf("%w: invalid Lean identifier length %d", ErrInvalidProof, len(s))
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		isLetter := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
		isDigit := c >= '0' && c <= '9'
		if i == 0 {
			if !isLetter {
				return fmt.Errorf("%w: Lean identifier %q must start with an ASCII letter", ErrInvalidProof, s)
			}
			continue
		}
		if !isLetter && !isDigit && c != '_' {
			return fmt.Errorf("%w: invalid character %q in Lean identifier %q", ErrInvalidProof, c, s)
		}
	}
	if _, reserved := leanReservedKeywords[s]; reserved {
		return fmt.Errorf("%w: reserved Lean keyword %q cannot be used as identifier", ErrInvalidProof, s)
	}
	return nil
}

func validateLeanNamespace(ns string) error {
	if len(ns) == 0 || len(ns) > 128 {
		return fmt.Errorf("%w: invalid Lean namespace length %d", ErrInvalidProof, len(ns))
	}
	for _, seg := range strings.Split(ns, ".") {
		if err := validateLeanIdentSegment(seg); err != nil {
			return fmt.Errorf("namespace %q: %w", ns, err)
		}
	}
	return nil
}

func validateLeanAxiomIdent(id string) error {
	if err := validateLeanIdentSegment(id); err != nil {
		return fmt.Errorf("axiom id %q: %w", id, err)
	}
	if strings.HasPrefix(id, "t_") || strings.HasPrefix(id, "synth_") || strings.HasPrefix(id, "op_") || strings.HasPrefix(id, "h_n") {
		return fmt.Errorf("%w: axiom id %q collides with reserved binder prefix", ErrInvalidProof, id)
	}
	return nil
}

func collectTermClosure(allTerms map[RawID]TermKey, seeds []RawID) (map[RawID]TermKey, error) {
	out := make(map[RawID]TermKey, len(seeds))
	stack := make([]RawID, 0, len(seeds))
	for _, id := range seeds {
		if _, seen := out[id]; seen {
			continue
		}
		tk, ok := allTerms[id]
		if !ok {
			return nil, fmt.Errorf("%w: missing term key for RawID %d", ErrInvalidProof, id)
		}
		out[id] = tk
		stack = append(stack, id)
	}
	for len(stack) > 0 {
		cur := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		tk := out[cur]
		for i := uint8(0); i < tk.Arity; i++ {
			ch := tk.Children[i]
			if _, seen := out[ch]; seen {
				continue
			}
			ctk, ok := allTerms[ch]
			if !ok {
				return nil, fmt.Errorf("%w: missing child term key for RawID %d", ErrInvalidProof, ch)
			}
			out[ch] = ctk
			stack = append(stack, ch)
		}
	}
	return out, nil
}

func termIdent(id RawID) string {
	if IsSyntheticRaw(id) {
		return fmt.Sprintf("synth_%d", id&^SyntheticRawBit)
	}
	return fmt.Sprintf("t_%d", id)
}

func opIdent(op OpID, arity uint8) string {
	return fmt.Sprintf("op_%d_%d", op, arity)
}

func nodeIdent(id int) string {
	return fmt.Sprintf("h_n%d", id)
}

func computeTermDepths(terms map[RawID]TermKey) (map[RawID]uint32, error) {
	depths := make(map[RawID]uint32, len(terms))
	state := make(map[RawID]uint8, len(terms)) // 1=visiting, 2=done
	var calc func(RawID) (uint32, error)
	calc = func(id RawID) (uint32, error) {
		if state[id] == 2 {
			return depths[id], nil
		}
		if state[id] == 1 {
			return 0, fmt.Errorf("%w: cyclic term key at RawID %d", ErrInvalidProof, id)
		}
		tk, ok := terms[id]
		if !ok {
			return 0, fmt.Errorf("%w: missing term key for RawID %d", ErrInvalidProof, id)
		}
		state[id] = 1
		var d uint32
		if tk.Arity > 0 {
			var maxC uint32
			for i := uint8(0); i < tk.Arity; i++ {
				cd, err := calc(tk.Children[i])
				if err != nil {
					return 0, err
				}
				if cd > maxC {
					maxC = cd
				}
			}
			d = maxC + 1
		}
		state[id] = 2
		depths[id] = d
		return d, nil
	}
	for id := range terms {
		if _, err := calc(id); err != nil {
			return nil, err
		}
	}
	return depths, nil
}

// EmitLeanProof renders a standalone, pure Init-only Lean 4 proof file (zero Mathlib,
// zero `sorry`, `#print axioms` audited) certifying that dag.TargetA = dag.TargetB follows
// solely from the surviving hypotheses in dag.UsedAxioms using Eq.refl, Eq.symm, Eq.trans,
// congrArg, and congr. When opts.PureInit437 is true, it emits strict Pure-Init Lean 4.37.0
// proofs clean under `-DwarningAsError=true -Dwarn.sorry=true` with `#print axioms <= {propext}`
// and zero `Classical.choice`; when false, legacy Lean 4.36.0 output is preserved 100%.
func EmitLeanProof(dag *ProofDAG, opts LeanEmitOptions) (string, error) {
	if err := dag.VerifyStructure(); err != nil {
		return "", err
	}
	if opts.PureInit437 {
		return emitLeanProofPureInit437(dag, opts)
	}
	ns := opts.Namespace
	if ns == "" {
		ns = "DredEgglogProof"
	}
	thm := opts.TheoremName
	if thm == "" {
		thm = "decremental_eq_proof"
	}

	depths, err := computeTermDepths(dag.Terms)
	if err != nil {
		return "", err
	}

	// Partition terms into arity-0 base constants and arity>0 composite term definitions,
	// and collect all referenced (Op, Arity) function symbols.
	var baseTerms []RawID
	var compTerms []RawID
	opSet := make(map[opArityKey]struct{})
	for id, tk := range dag.Terms {
		if tk.Arity == 0 {
			baseTerms = append(baseTerms, id)
		} else {
			compTerms = append(compTerms, id)
			opSet[opArityKey{op: tk.Op, arity: tk.Arity}] = struct{}{}
		}
	}
	slices.Sort(baseTerms)
	slices.SortFunc(compTerms, func(a, b RawID) int {
		if depths[a] != depths[b] {
			if depths[a] < depths[b] {
				return -1
			}
			return 1
		}
		if a < b {
			return -1
		}
		if a > b {
			return 1
		}
		return 0
	})
	ops := make([]opArityKey, 0, len(opSet))
	for k := range opSet {
		ops = append(ops, k)
	}
	slices.SortFunc(ops, func(a, b opArityKey) int {
		if a.op != b.op {
			if a.op < b.op {
				return -1
			}
			return 1
		}
		if a.arity < b.arity {
			return -1
		}
		if a.arity > b.arity {
			return 1
		}
		return 0
	})

	var b strings.Builder
	b.WriteString("/-\n")
	b.WriteString("  Auto-generated by Proof-Carrying Decremental Egglog (DRed-CC v2).\n")
	b.WriteString("  Pure Lean 4.36.0 Init-only proof certificate (axiom-free, complete term-mode proof).\n")
	fmt.Fprintf(&b, "  Target: %s = %s | Epoch: %d | Nodes: %d | Surviving axioms: %d\n",
		termIdent(dag.TargetA), termIdent(dag.TargetB), dag.Epoch, len(dag.Nodes), len(dag.UsedAxioms))
	if len(opts.RetractedAxioms) > 0 {
		cleanRet := make([]string, len(opts.RetractedAxioms))
		for i, r := range opts.RetractedAxioms {
			cleanRet[i] = sanitizeLeanComment(r)
		}
		fmt.Fprintf(&b, "  Retracted axioms excluded from context: %s\n", strings.Join(cleanRet, ", "))
	}
	b.WriteString("-/\n\n")
	fmt.Fprintf(&b, "namespace %s\n\n", ns)

	fmt.Fprintf(&b, "theorem %s\n", thm)
	b.WriteString("    (α : Type)\n")
	for _, ok := range ops {
		sig := make([]string, int(ok.arity)+1)
		for i := range sig {
			sig[i] = "α"
		}
		fmt.Fprintf(&b, "    (%s : %s)\n", opIdent(ok.op, ok.arity), strings.Join(sig, " → "))
	}
	for _, id := range baseTerms {
		tk := dag.Terms[id]
		if tk.ConstKey != "" {
			fmt.Fprintf(&b, "    (%s : α) -- op=%d key=%q\n", termIdent(id), tk.Op, sanitizeLeanComment(tk.ConstKey))
		} else {
			fmt.Fprintf(&b, "    (%s : α) -- op=%d\n", termIdent(id), tk.Op)
		}
	}
	b.WriteString("    :\n")

	// Local `let` bindings for composite terms in the theorem type (avoids exponential term blowup).
	writeCompLets := func(indent string) {
		for _, id := range compTerms {
			tk := dag.Terms[id]
			args := make([]string, tk.Arity)
			for i := uint8(0); i < tk.Arity; i++ {
				args[i] = termIdent(tk.Children[i])
			}
			fmt.Fprintf(&b, "%slet %s : α := %s %s\n", indent, termIdent(id), opIdent(tk.Op, tk.Arity), strings.Join(args, " "))
		}
	}
	writeCompLets("    ")

	// Surviving axiom hypotheses ONLY (retracted axioms are strictly absent from the telescope!).
	for _, ax := range dag.UsedAxioms {
		var ty strings.Builder
		for _, prem := range ax.Premises {
			fmt.Fprintf(&ty, "(%s = %s) → ", termIdent(prem.A), termIdent(prem.B))
		}
		fmt.Fprintf(&ty, "%s = %s", termIdent(ax.EndpointA), termIdent(ax.EndpointB))
		fmt.Fprintf(&b, "    (%s : %s) → -- kind=%s rule=%s epoch=%d rank=%d\n",
			ax.AxiomID, ty.String(), ax.Kind, sanitizeLeanComment(ax.RuleName), ax.Epoch, ax.Rank)
	}
	fmt.Fprintf(&b, "    %s = %s :=\n", termIdent(dag.TargetA), termIdent(dag.TargetB))

	// Pure term-mode proof body: zero tactic overhead, zero axioms!
	writeCompLets("  ")
	bodyIndent := "  "
	if len(dag.UsedAxioms) > 0 {
		axNames := make([]string, len(dag.UsedAxioms))
		for i, ax := range dag.UsedAxioms {
			axNames[i] = ax.AxiomID
		}
		fmt.Fprintf(&b, "  fun %s =>\n", strings.Join(axNames, " "))
		bodyIndent = "    "
	}

	for _, nd := range dag.Nodes {
		expr, err := emitProofNodeExpr(nd)
		if err != nil {
			return "", err
		}
		fmt.Fprintf(&b, "%slet %s : %s = %s := %s\n",
			bodyIndent, nodeIdent(nd.ID), termIdent(nd.Left), termIdent(nd.Right), expr)
	}
	fmt.Fprintf(&b, "%s%s\n\n", bodyIndent, nodeIdent(dag.RootID))

	if !opts.SuppressAxioms {
		fmt.Fprintf(&b, "#print axioms %s.%s\n\n", ns, thm)
	}
	fmt.Fprintf(&b, "end %s\n", ns)
	return b.String(), nil
}

func emitLeanProofPureInit437(dag *ProofDAG, opts LeanEmitOptions) (string, error) {
	ns := opts.Namespace
	if ns == "" {
		ns = "DredEgglogProof"
	}
	thm := opts.TheoremName
	if thm == "" {
		thm = "decremental_eq_proof"
	}
	if err := validateLeanNamespace(ns); err != nil {
		return "", err
	}
	if err := validateLeanIdentSegment(thm); err != nil {
		return "", fmt.Errorf("theorem name %q: %w", thm, err)
	}

	// Prune unreachable proof nodes so -DwarningAsError=true never flags dead `let h_n*` binders.
	reachable := make([]bool, len(dag.Nodes))
	stack := []int{dag.RootID}
	reachable[dag.RootID] = true
	for len(stack) > 0 {
		u := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, ch := range dag.Nodes[u].Children {
			if !reachable[ch] {
				reachable[ch] = true
				stack = append(stack, ch)
			}
		}
	}
	reachableNodes := make([]ProofNode, 0, len(dag.Nodes))
	usedAxiomIDs := make(map[string]struct{}, len(dag.UsedAxioms))
	for i := range dag.Nodes {
		if !reachable[i] {
			continue
		}
		nd := dag.Nodes[i]
		reachableNodes = append(reachableNodes, nd)
		if nd.Kind == ProofBase || nd.Kind == ProofRule {
			usedAxiomIDs[nd.AxiomID] = struct{}{}
		}
	}

	axiomByID := make(map[string]AxiomRef, len(dag.UsedAxioms))
	for _, ax := range dag.UsedAxioms {
		if prev, dup := axiomByID[ax.AxiomID]; dup {
			if prev.Kind != ax.Kind || prev.EndpointA != ax.EndpointA || prev.EndpointB != ax.EndpointB || !slices.Equal(prev.Premises, ax.Premises) {
				return "", fmt.Errorf("%w: conflicting duplicate axiom %q", ErrInvalidProof, ax.AxiomID)
			}
			continue
		}
		axiomByID[ax.AxiomID] = ax
	}

	reachableAxioms := make([]AxiomRef, 0, len(usedAxiomIDs))
	for axID := range usedAxiomIDs {
		ax, ok := axiomByID[axID]
		if !ok {
			return "", fmt.Errorf("%w: reachable node cites undeclared axiom %q", ErrInvalidProof, axID)
		}
		if err := validateLeanAxiomIdent(ax.AxiomID); err != nil {
			return "", err
		}
		reachableAxioms = append(reachableAxioms, ax)
	}
	slices.SortFunc(reachableAxioms, func(x, y AxiomRef) int {
		if x.Kind != y.Kind {
			if x.Kind == "base" {
				return -1
			}
			if y.Kind == "base" {
				return 1
			}
		}
		return strings.Compare(x.AxiomID, y.AxiomID)
	})

	// Verify ProofRule premise signatures match their child proof nodes before emitting Lean.
	for _, nd := range reachableNodes {
		if nd.Kind != ProofRule {
			continue
		}
		ax := axiomByID[nd.AxiomID]
		if len(nd.Children) != len(ax.Premises) {
			return "", fmt.Errorf("%w: ProofRule node %d has %d children, axiom %q expects %d premises",
				ErrInvalidProof, nd.ID, len(nd.Children), ax.AxiomID, len(ax.Premises))
		}
		for k, cid := range nd.Children {
			ch := dag.Nodes[cid]
			prem := ax.Premises[k]
			if ch.Left != prem.A || ch.Right != prem.B {
				return "", fmt.Errorf("%w: ProofRule node %d premise %d proves (%d=%d), want (%d=%d)",
					ErrInvalidProof, nd.ID, k, ch.Left, ch.Right, prem.A, prem.B)
			}
		}
	}

	// Build separate minimal term closures for theorem type and proof body so intermediate
	// congruence terms never trigger linter.unusedVariables under -DwarningAsError=true.
	bodySeeds := make([]RawID, 0, len(reachableNodes)*2)
	for _, nd := range reachableNodes {
		bodySeeds = append(bodySeeds, nd.Left, nd.Right)
	}
	bodyTerms, err := collectTermClosure(dag.Terms, bodySeeds)
	if err != nil {
		return "", err
	}

	typeSeeds := make([]RawID, 0, 2+len(reachableAxioms)*4)
	typeSeeds = append(typeSeeds, dag.TargetA, dag.TargetB)
	for _, ax := range reachableAxioms {
		typeSeeds = append(typeSeeds, ax.EndpointA, ax.EndpointB)
		for _, prem := range ax.Premises {
			typeSeeds = append(typeSeeds, prem.A, prem.B)
		}
	}
	typeTerms, err := collectTermClosure(dag.Terms, typeSeeds)
	if err != nil {
		return "", err
	}

	allTerms := make(map[RawID]TermKey, len(bodyTerms)+len(typeTerms))
	for id, tk := range bodyTerms {
		allTerms[id] = tk
	}
	for id, tk := range typeTerms {
		allTerms[id] = tk
	}
	depths, err := computeTermDepths(allTerms)
	if err != nil {
		return "", err
	}

	var baseTerms []RawID
	var typeCompTerms []RawID
	var bodyCompTerms []RawID
	opSet := make(map[opArityKey]struct{})
	for id, tk := range allTerms {
		if tk.Arity == 0 {
			baseTerms = append(baseTerms, id)
		} else {
			opSet[opArityKey{op: tk.Op, arity: tk.Arity}] = struct{}{}
		}
	}
	for id, tk := range typeTerms {
		if tk.Arity > 0 {
			typeCompTerms = append(typeCompTerms, id)
		}
	}
	for id, tk := range bodyTerms {
		if tk.Arity > 0 {
			bodyCompTerms = append(bodyCompTerms, id)
		}
	}
	slices.Sort(baseTerms)
	sortCompTerms := func(s []RawID) {
		slices.SortFunc(s, func(a, b RawID) int {
			if depths[a] != depths[b] {
				if depths[a] < depths[b] {
					return -1
				}
				return 1
			}
			if a < b {
				return -1
			}
			if a > b {
				return 1
			}
			return 0
		})
	}
	sortCompTerms(typeCompTerms)
	sortCompTerms(bodyCompTerms)

	ops := make([]opArityKey, 0, len(opSet))
	for k := range opSet {
		ops = append(ops, k)
	}
	slices.SortFunc(ops, func(a, b opArityKey) int {
		if a.op != b.op {
			if a.op < b.op {
				return -1
			}
			return 1
		}
		if a.arity < b.arity {
			return -1
		}
		if a.arity > b.arity {
			return 1
		}
		return 0
	})

	var b strings.Builder
	b.WriteString("/-\n")
	b.WriteString("  Auto-generated by Proof-Carrying Decremental Egglog (DRed-CC v2).\n")
	b.WriteString("  Pure Lean 4.37.0 Init-only proof certificate (axiom-free, constructive, complete term-mode proof).\n")
	fmt.Fprintf(&b, "  Target: %s = %s | Epoch: %d | Nodes: %d | Surviving axioms: %d\n",
		termIdent(dag.TargetA), termIdent(dag.TargetB), dag.Epoch, len(reachableNodes), len(reachableAxioms))
	if len(opts.RetractedAxioms) > 0 {
		cleanRet := make([]string, len(opts.RetractedAxioms))
		for i, r := range opts.RetractedAxioms {
			cleanRet[i] = sanitizeLeanComment(r)
		}
		fmt.Fprintf(&b, "  Retracted axioms excluded from context: %s\n", strings.Join(cleanRet, ", "))
	}
	b.WriteString("-/\n\n")
	b.WriteString("set_option autoImplicit false\n\n")
	fmt.Fprintf(&b, "namespace %s\n\n", ns)

	fmt.Fprintf(&b, "theorem %s\n", thm)
	b.WriteString("    (α : Type)\n")
	for _, ok := range ops {
		sig := make([]string, int(ok.arity)+1)
		for i := range sig {
			sig[i] = "α"
		}
		fmt.Fprintf(&b, "    (%s : %s)\n", opIdent(ok.op, ok.arity), strings.Join(sig, " → "))
	}
	for _, id := range baseTerms {
		tk := allTerms[id]
		if tk.ConstKey != "" {
			fmt.Fprintf(&b, "    (%s : α) -- op=%d key=%q\n", termIdent(id), tk.Op, sanitizeLeanComment(tk.ConstKey))
		} else {
			fmt.Fprintf(&b, "    (%s : α) -- op=%d\n", termIdent(id), tk.Op)
		}
	}
	b.WriteString("    :\n")

	writeCompLets := func(indent string, comp []RawID) {
		for _, id := range comp {
			tk := allTerms[id]
			args := make([]string, tk.Arity)
			for i := uint8(0); i < tk.Arity; i++ {
				args[i] = termIdent(tk.Children[i])
			}
			fmt.Fprintf(&b, "%slet %s : α := %s %s\n", indent, termIdent(id), opIdent(tk.Op, tk.Arity), strings.Join(args, " "))
		}
	}
	writeCompLets("    ", typeCompTerms)

	for _, ax := range reachableAxioms {
		var ty strings.Builder
		for _, prem := range ax.Premises {
			fmt.Fprintf(&ty, "(%s = %s) → ", termIdent(prem.A), termIdent(prem.B))
		}
		fmt.Fprintf(&ty, "%s = %s", termIdent(ax.EndpointA), termIdent(ax.EndpointB))
		fmt.Fprintf(&b, "    (%s : %s) → -- kind=%s rule=%s epoch=%d rank=%d\n",
			ax.AxiomID, ty.String(), ax.Kind, sanitizeLeanComment(ax.RuleName), ax.Epoch, ax.Rank)
	}
	fmt.Fprintf(&b, "    %s = %s :=\n", termIdent(dag.TargetA), termIdent(dag.TargetB))

	writeCompLets("  ", bodyCompTerms)
	bodyIndent := "  "
	if len(reachableAxioms) > 0 {
		axNames := make([]string, len(reachableAxioms))
		for i, ax := range reachableAxioms {
			axNames[i] = ax.AxiomID
		}
		fmt.Fprintf(&b, "  fun %s =>\n", strings.Join(axNames, " "))
		bodyIndent = "    "
	}

	for _, nd := range reachableNodes {
		expr, err := emitProofNodeExpr(nd)
		if err != nil {
			return "", err
		}
		fmt.Fprintf(&b, "%slet %s : %s = %s := %s\n",
			bodyIndent, nodeIdent(nd.ID), termIdent(nd.Left), termIdent(nd.Right), expr)
	}
	fmt.Fprintf(&b, "%s%s\n\n", bodyIndent, nodeIdent(dag.RootID))

	if !opts.SuppressAxioms {
		fmt.Fprintf(&b, "#print axioms %s.%s\n\n", ns, thm)
	}
	fmt.Fprintf(&b, "end %s\n", ns)
	return b.String(), nil
}

func emitProofNodeExpr(nd ProofNode) (string, error) {
	switch nd.Kind {
	case ProofRefl:
		return fmt.Sprintf("Eq.refl %s", termIdent(nd.Left)), nil
	case ProofBase:
		if nd.Reversed {
			return fmt.Sprintf("Eq.symm %s", nd.AxiomID), nil
		}
		return nd.AxiomID, nil
	case ProofCong:
		if len(nd.Children) == 0 {
			return "", fmt.Errorf("%w: ProofCong node %d has 0 children", ErrInvalidProof, nd.ID)
		}
		// k=1: congrArg op h0
		// k=2: congr (congrArg op h0) h1
		// k=3: congr (congr (congrArg op h0) h1) h2
		// k=4: congr (congr (congr (congrArg op h0) h1) h2) h3
		acc := fmt.Sprintf("congrArg %s %s", opIdent(nd.Op, nd.Arity), nodeIdent(nd.Children[0]))
		for i := 1; i < len(nd.Children); i++ {
			acc = fmt.Sprintf("congr (%s) %s", acc, nodeIdent(nd.Children[i]))
		}
		return acc, nil
	case ProofRule:
		var call string
		if len(nd.Children) == 0 {
			call = nd.AxiomID
		} else {
			args := make([]string, len(nd.Children))
			for i, cid := range nd.Children {
				args[i] = nodeIdent(cid)
			}
			call = fmt.Sprintf("%s %s", nd.AxiomID, strings.Join(args, " "))
		}
		if nd.Reversed {
			if len(nd.Children) == 0 {
				return fmt.Sprintf("Eq.symm %s", call), nil
			}
			return fmt.Sprintf("Eq.symm (%s)", call), nil
		}
		return call, nil
	case ProofTrans:
		if len(nd.Children) == 0 {
			return fmt.Sprintf("Eq.refl %s", termIdent(nd.Left)), nil
		}
		acc := nodeIdent(nd.Children[0])
		for i := 1; i < len(nd.Children); i++ {
			if i == 1 {
				acc = fmt.Sprintf("Eq.trans %s %s", acc, nodeIdent(nd.Children[i]))
			} else {
				acc = fmt.Sprintf("Eq.trans (%s) %s", acc, nodeIdent(nd.Children[i]))
			}
		}
		return acc, nil
	default:
		return "", fmt.Errorf("%w: unsupported ProofNodeKind %d", ErrInvalidProof, nd.Kind)
	}
}

// FindLeanBinary locates an installed `lean` executable on PATH, elan, or standard Windows WinGet links.
func FindLeanBinary() (string, error) {
	if p, err := exec.LookPath("lean"); err == nil {
		return p, nil
	}
	var candidates []string
	if home, err := os.UserHomeDir(); err == nil && home != "" {
		candidates = append(candidates,
			filepath.Join(home, ".elan", "bin", "lean.exe"),
			filepath.Join(home, ".elan", "bin", "lean"),
		)
		matches, _ := filepath.Glob(filepath.Join(home, ".elan", "toolchains", "*", "bin", "lean.exe"))
		candidates = append(candidates, matches...)
	}
	candidates = append(candidates, `C:\Program Files\WinGet\Links\lean.exe`)
	for _, c := range candidates {
		if info, err := os.Stat(c); err == nil && !info.IsDir() {
			return c, nil
		}
	}
	return "", errors.New("egglog: lean binary not found on PATH or elan")
}

func parseAxiomLine(line string) ([]string, bool) {
	if strings.Contains(line, "does not depend on any axioms") {
		return nil, true
	}
	const marker = "depends on axioms:"
	idx := strings.Index(line, marker)
	if idx < 0 {
		return nil, false
	}
	rest := strings.TrimSpace(line[idx+len(marker):])
	rest = strings.TrimPrefix(rest, "[")
	rest = strings.TrimSuffix(rest, "]")
	if strings.TrimSpace(rest) == "" {
		return nil, true
	}
	parts := strings.Split(rest, ",")
	axioms := make([]string, 0, len(parts))
	for _, p := range parts {
		if name := strings.TrimSpace(p); name != "" {
			axioms = append(axioms, name)
		}
	}
	return axioms, true
}

func runLeanVerify(leanBin, leanSrc string, extraArgs []string) (LeanVerifyResult, error) {
	tmpDir, err := os.MkdirTemp("", "dred-egglog-lean-*")
	if err != nil {
		return LeanVerifyResult{}, err
	}
	defer os.RemoveAll(tmpDir)

	path := filepath.Join(tmpDir, "ProofCert.lean")
	if err := os.WriteFile(path, []byte(leanSrc), 0o600); err != nil {
		return LeanVerifyResult{}, err
	}

	args := make([]string, 0, len(extraArgs)+1)
	args = append(args, extraArgs...)
	args = append(args, path)
	cmd := exec.Command(leanBin, args...)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	runErr := cmd.Run()

	res := LeanVerifyResult{
		LeanPath: leanBin,
		Stdout:   stdout.String(),
		Stderr:   stderr.String(),
	}
	if runErr != nil {
		var exitErr *exec.ExitError
		if errors.As(runErr, &exitErr) {
			res.ExitCode = exitErr.ExitCode()
		} else {
			res.ExitCode = -1
		}
	}
	seenAx := make(map[string]struct{})
	for _, line := range strings.Split(res.Stdout+"\n"+res.Stderr, "\n") {
		trimmed := strings.TrimSpace(line)
		axioms, isAx := parseAxiomLine(trimmed)
		if !isAx {
			continue
		}
		res.AxiomLines = append(res.AxiomLines, trimmed)
		for _, ax := range axioms {
			if _, ok := seenAx[ax]; !ok {
				seenAx[ax] = struct{}{}
				res.Axioms = append(res.Axioms, ax)
			}
			if ax == "sorryAx" {
				res.HasSorryAx = true
			}
		}
	}
	slices.Sort(res.Axioms)
	return res, runErr
}

// VerifyLeanProof writes leanSrc to a temporary `.lean` file, runs `lean` directly,
// and audits both exit code and `#print axioms` lines for zero `sorryAx` / custom axioms.
func VerifyLeanProof(leanSrc string) (LeanVerifyResult, error) {
	leanBin, err := FindLeanBinary()
	if err != nil {
		return LeanVerifyResult{}, err
	}
	res, runErr := runLeanVerify(leanBin, leanSrc, nil)
	if runErr != nil {
		return res, fmt.Errorf("lean verification failed (rc=%d): %s %s", res.ExitCode, strings.TrimSpace(res.Stdout), strings.TrimSpace(res.Stderr))
	}
	if res.HasSorryAx {
		return res, fmt.Errorf("lean verification tainted by sorryAx: %v", res.AxiomLines)
	}
	return res, nil
}

// VerifyLeanProofStrict runs `lean -DwarningAsError=true -Dwarn.sorry=true` and enforces
// Pure-Init Lean 4.37.0 hygiene: zero Mathlib imports, exit code 0, non-empty `#print axioms`
// audit, and axioms strictly subset of `{propext}` (zero `Classical.choice`, zero `sorryAx`,
// zero `native_decide`, zero custom axioms).
func VerifyLeanProofStrict(leanSrc string) (LeanVerifyResult, error) {
	leanBin, err := FindLeanBinary()
	if err != nil {
		return LeanVerifyResult{}, err
	}
	return VerifyLeanProofStrictWithBinary(leanBin, leanSrc)
}

// VerifyLeanProofStrictWithBinary runs strict Pure-Init Lean 4.37.0 verification using an
// explicit `lean` executable path.
func VerifyLeanProofStrictWithBinary(leanBin, leanSrc string) (LeanVerifyResult, error) {
	for _, line := range strings.Split(leanSrc, "\n") {
		fields := strings.Fields(line)
		if len(fields) >= 2 && fields[0] == "import" && (fields[1] == "Mathlib" || strings.HasPrefix(fields[1], "Mathlib.")) {
			return LeanVerifyResult{LeanPath: leanBin, ExitCode: -1}, errors.New("lean strict verification rejected Mathlib import")
		}
	}
	res, runErr := runLeanVerify(leanBin, leanSrc, []string{"-DwarningAsError=true", "-Dwarn.sorry=true"})
	if runErr != nil {
		return res, fmt.Errorf("lean strict verification failed (rc=%d): %s %s", res.ExitCode, strings.TrimSpace(res.Stdout), strings.TrimSpace(res.Stderr))
	}
	if len(res.AxiomLines) == 0 {
		return res, errors.New("lean strict verification missing #print axioms output")
	}
	for _, ax := range res.Axioms {
		if ax != "propext" {
			return res, fmt.Errorf("lean strict verification rejected disallowed axiom %q (allowed <= {propext}; lines=%v)", ax, res.AxiomLines)
		}
	}
	return res, nil
}
