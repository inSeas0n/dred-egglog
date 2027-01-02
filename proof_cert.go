package egglog

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"slices"
	"strconv"
	"strings"
)

// MachCertV1 schema and PCAB Level-2 binding constants.
const (
	MachCertSchemaV1      = "dred.egglog.cert.v1"
	PCABLevel2            = 2
	PCABLevel2Label       = "compiled_isa_verified"
	pcabL2StackMaxPayload = 8192
)

// pcabLevel2DomainPrefix is the 21-byte domain-separation prefix:
// 0x02 || ASCII("DRED_EGGLOG_CERT_V1\x00").
var pcabLevel2DomainPrefix = [21]byte{
	0x02,
	'D', 'R', 'E', 'D', '_', 'E', 'G', 'G', 'L', 'O', 'G', '_', 'C', 'E', 'R', 'T', '_', 'V', '1', 0x00,
}

// CertStepKind identifies one inference step in a zero-allocation MachCert-Egg
// congruence-closure rewrite certificate.
type CertStepKind uint8

const (
	StepRefl CertStepKind = iota
	StepSymm
	StepTrans
	StepCong
	StepRuleApp
)

// String returns the canonical lowercase name of the certificate step kind.
func (k CertStepKind) String() string {
	switch k {
	case StepRefl:
		return "refl"
	case StepSymm:
		return "symm"
	case StepTrans:
		return "trans"
	case StepCong:
		return "cong"
	case StepRuleApp:
		return "rule_app"
	default:
		return "unknown"
	}
}

func (k CertStepKind) leanCtor() string {
	switch k {
	case StepRefl:
		return ".refl"
	case StepSymm:
		return ".symm"
	case StepTrans:
		return ".trans"
	case StepCong:
		return ".cong"
	case StepRuleApp:
		return ".ruleApp"
	default:
		return ".refl"
	}
}

// CertFailCode is the deterministic fail-closed status code returned by VerifyCertStack.
type CertFailCode uint8

const (
	CertOK CertFailCode = iota
	CertErrEmptySteps
	CertErrBadTermID
	CertErrBadKind
	CertErrReflMismatch
	CertErrSymmMismatch
	CertErrTransMismatch
	CertErrBadStepRef
	CertErrCongOpMismatch
	CertErrCongArity
	CertErrCongChildMismatch
	CertErrBadRuleID
	CertErrRuleMismatch
	CertErrTargetMismatch
)

// String returns the canonical snake_case code string shared between Go and Python verifiers.
func (c CertFailCode) String() string {
	switch c {
	case CertOK:
		return "ok"
	case CertErrEmptySteps:
		return "empty_steps"
	case CertErrBadTermID:
		return "bad_term_id"
	case CertErrBadKind:
		return "bad_kind"
	case CertErrReflMismatch:
		return "refl_mismatch"
	case CertErrSymmMismatch:
		return "symm_mismatch"
	case CertErrTransMismatch:
		return "trans_mismatch"
	case CertErrBadStepRef:
		return "bad_step_ref"
	case CertErrCongOpMismatch:
		return "cong_op_mismatch"
	case CertErrCongArity:
		return "cong_arity"
	case CertErrCongChildMismatch:
		return "cong_child_mismatch"
	case CertErrBadRuleID:
		return "bad_rule_id"
	case CertErrRuleMismatch:
		return "rule_mismatch"
	case CertErrTargetMismatch:
		return "target_mismatch"
	default:
		return "unknown_fail_code"
	}
}

// Compact 32-bit ISA operator IDs used by BuildBenchmarkISACert and unfolded BitVec32 emission.
const (
	CertOpVar     uint16 = 0
	CertOpConst32 uint16 = 1
	CertOpAdd32   uint16 = 2
	CertOpSub32   uint16 = 3
	CertOpXor32   uint16 = 4
	CertOpAnd32   uint16 = 5
	CertOpOr32    uint16 = 6
	CertOpShl32   uint16 = 7
	CertOpShr32   uint16 = 8
	CertOpRotr32  uint16 = 9
	CertOpPair32  uint16 = 10
	CertOpQuad32  uint16 = 11
	CertOpNot32   uint16 = 12
)

// CertTerm is a strictly pointer-free (noscan) value representation of one term node
// in a congruence-closure certificate. Field order matches canonical alphabetical JSON keys.
type CertTerm struct {
	Args     [4]uint32 `json:"args"`
	Arity    uint8     `json:"arity"`
	ConstVal uint32    `json:"const_val"`
	Op       uint16    `json:"op"`
}

// CertRewriteRule is a strictly pointer-free (noscan) directed rewrite axiom (LHS = RHS).
// Optional human-readable names live outside the hot path in MachCertV1.RuleNames.
type CertRewriteRule struct {
	LHS uint32 `json:"lhs"`
	RHS uint32 `json:"rhs"`
}

// CertStep is a strictly pointer-free (noscan) proof step in a topologically ordered
// congruence-closure DAG. Every SubA/SubB/ChildSteps reference must be strictly < step index.
type CertStep struct {
	ChildSteps [4]uint32    `json:"child_steps"`
	Kind       CertStepKind `json:"kind"`
	LHS        uint32       `json:"lhs"`
	RHS        uint32       `json:"rhs"`
	RuleID     uint32       `json:"rule_id"`
	SubA       uint32       `json:"sub_a"`
	SubB       uint32       `json:"sub_b"`
}

// machCertPayloadV1 is the canonical unsigned JSON payload hashed into PCABL2Digest.
// Fields are strictly sorted in ASCII alphabetical JSON-key order to guarantee bit-exact
// parity with Python json.dumps(..., sort_keys=True, separators=(",", ":"), ensure_ascii=True).
type machCertPayloadV1 struct {
	PCABLevel      int               `json:"pcab_level"`
	PCABLevelLabel string            `json:"pcab_level_label"`
	RuleNames      []string          `json:"rule_names,omitempty"`
	Rules          []CertRewriteRule `json:"rules"`
	Schema         string            `json:"schema"`
	Steps          []CertStep        `json:"steps"`
	TargetLHS      uint32            `json:"target_lhs"`
	TargetRHS      uint32            `json:"target_rhs"`
	Terms          []CertTerm        `json:"terms"`
}

// MachCertV1 is the canonical PCAB Level-2 bound congruence-closure rewrite certificate.
type MachCertV1 struct {
	PCABL2Digest   string            `json:"pcab_l2_digest"`
	PCABLevel      int               `json:"pcab_level"`
	PCABLevelLabel string            `json:"pcab_level_label"`
	RuleNames      []string          `json:"rule_names,omitempty"`
	Rules          []CertRewriteRule `json:"rules"`
	Schema         string            `json:"schema"`
	Steps          []CertStep        `json:"steps"`
	TargetLHS      uint32            `json:"target_lhs"`
	TargetRHS      uint32            `json:"target_rhs"`
	Terms          []CertTerm        `json:"terms"`
}

var (
	ErrInvalidMachCert = errors.New("egglog: invalid machcert rewrite certificate")
)

// VerifyCertStack replays every proof step strictly in topological order (0..len(steps)-1)
// with zero heap allocations (0 B/op, 0 allocs/op), failing closed on any bounds violation,
// cyclic/forward step reference, arity/op mismatch, child mismatch, rule mismatch, or wrong target.
func VerifyCertStack(terms []CertTerm, rules []CertRewriteRule, steps []CertStep, lhs, rhs uint32) (bool, CertFailCode) {
	if len(steps) == 0 {
		return false, CertErrEmptySteps
	}
	nTerms := uint64(len(terms))
	nRules := uint64(len(rules))

	for i := 0; i < len(steps); i++ {
		s := steps[i]
		if uint64(s.LHS) >= nTerms || uint64(s.RHS) >= nTerms {
			return false, CertErrBadTermID
		}
		ui := uint64(i)

		switch s.Kind {
		case StepRefl:
			if s.LHS != s.RHS {
				return false, CertErrReflMismatch
			}

		case StepSymm:
			if uint64(s.SubA) >= ui {
				return false, CertErrBadStepRef
			}
			prev := steps[s.SubA]
			if prev.LHS != s.RHS || prev.RHS != s.LHS {
				return false, CertErrSymmMismatch
			}

		case StepTrans:
			if uint64(s.SubA) >= ui || uint64(s.SubB) >= ui {
				return false, CertErrBadStepRef
			}
			pa := steps[s.SubA]
			pb := steps[s.SubB]
			if pa.LHS != s.LHS || pb.RHS != s.RHS {
				return false, CertErrTransMismatch
			}
			if pa.RHS != pb.LHS { // MUTANT_ANCHOR_TRANS_MID
				return false, CertErrTransMismatch
			}

		case StepCong:
			tL := terms[s.LHS]
			tR := terms[s.RHS]
			if tL.Op != tR.Op {
				return false, CertErrCongOpMismatch
			}
			if tL.Arity != tR.Arity || tL.Arity < 1 || tL.Arity > 4 {
				return false, CertErrCongArity
			}
			for k := uint8(0); k < tL.Arity; k++ {
				if uint64(tL.Args[k]) >= nTerms || uint64(tR.Args[k]) >= nTerms {
					return false, CertErrBadTermID
				}
				csIdx := s.ChildSteps[k]
				if uint64(csIdx) >= ui {
					return false, CertErrBadStepRef
				}
				ch := steps[csIdx]
				if ch.LHS != tL.Args[k] || ch.RHS != tR.Args[k] { // MUTANT_ANCHOR_CONG_CHILD
					return false, CertErrCongChildMismatch
				}
			}

		case StepRuleApp:
			if uint64(s.RuleID) >= nRules {
				return false, CertErrBadRuleID
			}
			r := rules[s.RuleID]
			if uint64(r.LHS) >= nTerms || uint64(r.RHS) >= nTerms {
				return false, CertErrBadTermID
			}
			if s.LHS != r.LHS || s.RHS != r.RHS { // MUTANT_ANCHOR_RULE_ENDPOINTS
				return false, CertErrRuleMismatch
			}

		default:
			return false, CertErrBadKind
		}
	}

	if uint64(lhs) >= nTerms || uint64(rhs) >= nTerms {
		return false, CertErrBadTermID
	}
	last := steps[len(steps)-1]
	if last.LHS != lhs || last.RHS != rhs {
		return false, CertErrTargetMismatch
	}
	return true, CertOK
}

// ComputePCABLevel2DigestInto computes the domain-separated PCAB Level-2 SHA-256 digest:
//
//	SHA-256(0x02 || "DRED_EGGLOG_CERT_V1\x00" || certBytes)
//
// Payloads <= 8192 bytes execute strictly on a stack buffer with 0 B/op, 0 allocs/op.
func ComputePCABLevel2DigestInto(dst *[32]byte, certBytes []byte) {
	if len(certBytes) <= pcabL2StackMaxPayload {
		var stackBuf [21 + pcabL2StackMaxPayload]byte
		copy(stackBuf[:21], pcabLevel2DomainPrefix[:])
		copy(stackBuf[21:], certBytes)
		*dst = sha256.Sum256(stackBuf[:21+len(certBytes)])
		return
	}
	h := sha256.New()
	_, _ = h.Write(pcabLevel2DomainPrefix[:])
	_, _ = h.Write(certBytes)
	var sum [32]byte
	h.Sum(sum[:0])
	*dst = sum
}

// ComputePCABLevel2DigestHex returns the lowercase 64-char hex PCAB Level-2 digest of certBytes.
func ComputePCABLevel2DigestHex(certBytes []byte) string {
	var sum [32]byte
	ComputePCABLevel2DigestInto(&sum, certBytes)
	return hex.EncodeToString(sum[:])
}

func normalizeMachCertDefaults(cert MachCertV1) MachCertV1 {
	if cert.Schema == "" {
		cert.Schema = MachCertSchemaV1
	}
	if cert.PCABLevel == 0 {
		cert.PCABLevel = PCABLevel2
	}
	if cert.PCABLevelLabel == "" {
		cert.PCABLevelLabel = PCABLevel2Label
	}
	if cert.Terms == nil {
		cert.Terms = []CertTerm{}
	}
	if cert.Rules == nil {
		cert.Rules = []CertRewriteRule{}
	}
	if cert.Steps == nil {
		cert.Steps = []CertStep{}
	}
	return cert
}

// CanonicalCertPayloadBytes encodes the canonical unsigned MachCertV1 payload as compact,
// deterministic ASCII JSON (keys strictly sorted, no spaces, no trailing newline, 0 CR bytes).
func CanonicalCertPayloadBytes(cert MachCertV1) ([]byte, error) {
	norm := normalizeMachCertDefaults(cert)
	payload := machCertPayloadV1{
		PCABLevel:      norm.PCABLevel,
		PCABLevelLabel: norm.PCABLevelLabel,
		RuleNames:      norm.RuleNames,
		Rules:          norm.Rules,
		Schema:         norm.Schema,
		Steps:          norm.Steps,
		TargetLHS:      norm.TargetLHS,
		TargetRHS:      norm.TargetRHS,
		Terms:          norm.Terms,
	}
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(payload); err != nil {
		return nil, err
	}
	out := bytes.TrimSuffix(buf.Bytes(), []byte("\n"))
	if bytes.IndexByte(out, '\r') >= 0 {
		return nil, fmt.Errorf("%w: unexpected CR byte in canonical JSON", ErrInvalidMachCert)
	}
	return out, nil
}

// EmitCanonicalJSON verifies cert fail-closed, computes its domain-separated PCAB Level-2
// SHA-256 digest over CanonicalCertPayloadBytes, and emits deterministic LF-only JSON.
func EmitCanonicalJSON(cert MachCertV1) ([]byte, error) {
	norm := normalizeMachCertDefaults(cert)
	if norm.Schema != MachCertSchemaV1 {
		return nil, fmt.Errorf("%w: unsupported schema %q", ErrInvalidMachCert, norm.Schema)
	}
	if norm.PCABLevel != PCABLevel2 || norm.PCABLevelLabel != PCABLevel2Label {
		return nil, fmt.Errorf("%w: invalid PCAB level (%d, %q)", ErrInvalidMachCert, norm.PCABLevel, norm.PCABLevelLabel)
	}
	ok, code := VerifyCertStack(norm.Terms, norm.Rules, norm.Steps, norm.TargetLHS, norm.TargetRHS)
	if !ok {
		return nil, fmt.Errorf("%w: verification failed (%s)", ErrInvalidMachCert, code.String())
	}
	payloadBytes, err := CanonicalCertPayloadBytes(norm)
	if err != nil {
		return nil, err
	}
	norm.PCABL2Digest = ComputePCABLevel2DigestHex(payloadBytes)

	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(norm); err != nil {
		return nil, err
	}
	out := buf.Bytes()
	if bytes.IndexByte(out, '\r') >= 0 {
		return nil, fmt.Errorf("%w: unexpected CR byte in emitted JSON", ErrInvalidMachCert)
	}
	return out, nil
}

// EmitPureInitLeanProof emits a deterministic, LF-only, standalone Pure-Init Lean 4.37.1
// reflected proof certificate (`checkCert` + `:= rfl` witness, 0 axioms, 0 sorry, 0 Mathlib).
func EmitPureInitLeanProof(cert MachCertV1, namespace, theoremName string) (string, error) {
	ok, code := VerifyCertStack(cert.Terms, cert.Rules, cert.Steps, cert.TargetLHS, cert.TargetRHS)
	if !ok {
		return "", fmt.Errorf("%w: cannot emit Lean proof (%s)", ErrInvalidMachCert, code.String())
	}
	if namespace == "" {
		namespace = "MachCertEggProof"
	}
	if theoremName == "" {
		theoremName = "machcert_valid"
	}
	if err := validateLeanNamespace(namespace); err != nil {
		return "", err
	}
	if err := validateLeanIdentSegment(theoremName); err != nil {
		return "", fmt.Errorf("theorem name %q: %w", theoremName, err)
	}

	var b strings.Builder
	b.WriteString("set_option autoImplicit false\n")
	b.WriteString("set_option maxRecDepth 8192\n")
	fmt.Fprintf(&b, "namespace %s\n", namespace)
	b.WriteString("inductive CKind | refl | symm | trans | cong | ruleApp\n")
	b.WriteString("structure CTerm where (op arity a0 a1 a2 a3 cval : Nat)\n")
	b.WriteString("structure CRule where (lhs rhs : Nat)\n")
	b.WriteString("structure CStep where (kind : CKind) (lhs rhs sa sb rid c0 c1 c2 c3 : Nat)\n")
	b.WriteString("def argAt (t : CTerm) : Nat → Nat | 0 => t.a0 | 1 => t.a1 | 2 => t.a2 | _ => t.a3\n")
	b.WriteString("def childAt (s : CStep) : Nat → Nat | 0 => s.c0 | 1 => s.c1 | 2 => s.c2 | _ => s.c3\n")
	b.WriteString("def checkCongArgs (steps : List CStep) (tL tR : CTerm) (s : CStep) (i : Nat) : Nat → Bool\n")
	b.WriteString("  | 0 => true\n")
	b.WriteString("  | k + 1 => checkCongArgs steps tL tR s i k &&\n")
	b.WriteString("    let ci := childAt s k; if ci < i then if h : ci < steps.length then (steps[ci]).lhs == argAt tL k && (steps[ci]).rhs == argAt tR k else false else false\n")
	b.WriteString("def checkStep (terms : List CTerm) (rules : List CRule) (steps : List CStep) (i : Nat) (s : CStep) : Bool :=\n")
	b.WriteString("  if hL : s.lhs < terms.length then if hR : s.rhs < terms.length then\n")
	b.WriteString("    match s.kind with\n")
	b.WriteString("    | .refl => s.lhs == s.rhs\n")
	b.WriteString("    | .symm => if s.sa < i then if h : s.sa < steps.length then (steps[s.sa]).lhs == s.rhs && (steps[s.sa]).rhs == s.lhs else false else false\n")
	b.WriteString("    | .trans => if s.sa < i && s.sb < i then if ha : s.sa < steps.length then if hb : s.sb < steps.length then (steps[s.sa]).lhs == s.lhs && (steps[s.sa]).rhs == (steps[s.sb]).lhs && (steps[s.sb]).rhs == s.rhs else false else false else false\n")
	b.WriteString("    | .cong => (terms[s.lhs]).op == (terms[s.rhs]).op && (terms[s.lhs]).arity == (terms[s.rhs]).arity && 1 <= (terms[s.lhs]).arity && (terms[s.lhs]).arity <= 4 && checkCongArgs steps terms[s.lhs] terms[s.rhs] s i (terms[s.lhs]).arity\n")
	b.WriteString("    | .ruleApp => if hr : s.rid < rules.length then (rules[s.rid]).lhs < terms.length && (rules[s.rid]).rhs < terms.length && s.lhs == (rules[s.rid]).lhs && s.rhs == (rules[s.rid]).rhs else false\n")
	b.WriteString("  else false else false\n")
	b.WriteString("def checkPrefix (terms : List CTerm) (rules : List CRule) (steps : List CStep) : Nat → Bool\n")
	b.WriteString("  | 0 => true\n")
	b.WriteString("  | n + 1 => if hn : n < steps.length then if checkStep terms rules steps n steps[n] then checkPrefix terms rules steps n else false else false\n")
	b.WriteString("def checkCert (terms : List CTerm) (rules : List CRule) (steps : List CStep) (lhs rhs : Nat) : Bool :=\n")
	b.WriteString("  if hne : 0 < steps.length then if lhs < terms.length && rhs < terms.length && checkPrefix terms rules steps steps.length then (steps[steps.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).lhs == lhs && (steps[steps.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).rhs == rhs else false else false\n")

	// Emit packed term, rule, and step witness tables (multiple entries per line for compact reflection).
	writePackedList(&b, "private def certTerms : List CTerm := [", len(cert.Terms), 16, func(i int) string {
		t := cert.Terms[i]
		return fmt.Sprintf("⟨%d,%d,%d,%d,%d,%d,%d⟩", t.Op, t.Arity, t.Args[0], t.Args[1], t.Args[2], t.Args[3], t.ConstVal)
	})
	writePackedList(&b, "private def certRules : List CRule := [", len(cert.Rules), 24, func(i int) string {
		r := cert.Rules[i]
		return fmt.Sprintf("⟨%d,%d⟩", r.LHS, r.RHS)
	})
	writePackedList(&b, "private def certSteps : List CStep := [", len(cert.Steps), 12, func(i int) string {
		s := cert.Steps[i]
		return fmt.Sprintf("⟨%s,%d,%d,%d,%d,%d,%d,%d,%d,%d⟩",
			s.Kind.leanCtor(), s.LHS, s.RHS, s.SubA, s.SubB, s.RuleID,
			s.ChildSteps[0], s.ChildSteps[1], s.ChildSteps[2], s.ChildSteps[3])
	})

	fmt.Fprintf(&b, "theorem %s : checkCert certTerms certRules certSteps %d %d = true := rfl\n",
		theoremName, cert.TargetLHS, cert.TargetRHS)
	fmt.Fprintf(&b, "#print axioms %s.%s\n", namespace, theoremName)
	fmt.Fprintf(&b, "end %s\n", namespace)
	return b.String(), nil
}

func writePackedList(b *strings.Builder, header string, n, perLine int, elemFn func(int) string) {
	b.WriteString(header)
	if n == 0 {
		b.WriteString("]\n")
		return
	}
	for i := 0; i < n; i++ {
		if i > 0 {
			if i%perLine == 0 {
				b.WriteString(",\n  ")
			} else {
				b.WriteString(", ")
			}
		}
		b.WriteString(elemFn(i))
	}
	b.WriteString("]\n")
}

// EmitUnfoldedLeanProofBaseline emits the equivalent explicit, non-reflected, step-by-step
// Pure-Init Lean 4.37.1 proof over BitVec 32 using explicit let-bound composite terms,
// Eq.refl / Eq.symm / Eq.trans / congrArg / congr steps, and rule hypotheses.
func EmitUnfoldedLeanProofBaseline(cert MachCertV1, namespace, theoremName string) (string, error) {
	ok, code := VerifyCertStack(cert.Terms, cert.Rules, cert.Steps, cert.TargetLHS, cert.TargetRHS)
	if !ok {
		return "", fmt.Errorf("%w: cannot emit unfolded Lean proof (%s)", ErrInvalidMachCert, code.String())
	}
	if namespace == "" {
		namespace = "MachCertEggUnfolded"
	}
	if theoremName == "" {
		theoremName = "machcert_unfolded_eq"
	}
	if err := validateLeanNamespace(namespace); err != nil {
		return "", err
	}
	if err := validateLeanIdentSegment(theoremName); err != nil {
		return "", fmt.Errorf("theorem name %q: %w", theoremName, err)
	}

	// Collect reachable steps from the root step so the unfolded proof has zero dead binders.
	nSteps := len(cert.Steps)
	reachStep := make([]bool, nSteps)
	stack := []int{nSteps - 1}
	reachStep[nSteps-1] = true
	for len(stack) > 0 {
		u := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		st := cert.Steps[u]
		switch st.Kind {
		case StepSymm:
			if !reachStep[st.SubA] {
				reachStep[st.SubA] = true
				stack = append(stack, int(st.SubA))
			}
		case StepTrans:
			if !reachStep[st.SubA] {
				reachStep[st.SubA] = true
				stack = append(stack, int(st.SubA))
			}
			if !reachStep[st.SubB] {
				reachStep[st.SubB] = true
				stack = append(stack, int(st.SubB))
			}
		case StepCong:
			arity := cert.Terms[st.LHS].Arity
			for k := uint8(0); k < arity; k++ {
				ci := int(st.ChildSteps[k])
				if !reachStep[ci] {
					reachStep[ci] = true
					stack = append(stack, ci)
				}
			}
		}
	}

	// Collect reachable rules and terms (transitively closing term arguments).
	usedRule := make(map[uint32]struct{})
	reachTerm := make([]bool, len(cert.Terms))
	var markTerm func(uint32)
	markTerm = func(tid uint32) {
		if int(tid) >= len(cert.Terms) || reachTerm[tid] {
			return
		}
		reachTerm[tid] = true
		t := cert.Terms[tid]
		for k := uint8(0); k < t.Arity && k < 4; k++ {
			if int(t.Args[k]) < len(cert.Terms) {
				markTerm(t.Args[k])
			}
		}
	}
	markTerm(cert.TargetLHS)
	markTerm(cert.TargetRHS)
	for i, st := range cert.Steps {
		if !reachStep[i] {
			continue
		}
		markTerm(st.LHS)
		markTerm(st.RHS)
		if st.Kind == StepRuleApp {
			usedRule[st.RuleID] = struct{}{}
		}
	}

	// Compute topological order of reachable terms (detect cycles in term arguments).
	termOrder := make([]uint32, 0, len(cert.Terms))
	termColor := make([]uint8, len(cert.Terms)) // 0=unvisited, 1=visiting, 2=done
	acyclicTerms := true
	var dfsTerm func(uint32)
	dfsTerm = func(tid uint32) {
		if termColor[tid] == 2 {
			return
		}
		if termColor[tid] == 1 {
			acyclicTerms = false
			return
		}
		termColor[tid] = 1
		t := cert.Terms[tid]
		for k := uint8(0); k < t.Arity && k < 4; k++ {
			if int(t.Args[k]) < len(cert.Terms) && reachTerm[t.Args[k]] {
				dfsTerm(t.Args[k])
			}
		}
		termColor[tid] = 2
		termOrder = append(termOrder, tid)
	}
	for tid := uint32(0); int(tid) < len(cert.Terms); tid++ {
		if reachTerm[tid] {
			dfsTerm(tid)
		}
	}

	// Collect all distinct (op, arity) function symbols for arity >= 1.
	type certOpKey struct {
		op    uint16
		arity uint8
	}
	opSet := make(map[certOpKey]struct{})
	var baseVars []uint32
	var compTerms []uint32
	for _, tid := range termOrder {
		t := cert.Terms[tid]
		if t.Arity == 0 || !acyclicTerms {
			if t.Op != CertOpConst32 || !acyclicTerms {
				baseVars = append(baseVars, tid)
			}
		} else {
			opSet[certOpKey{op: t.Op, arity: t.Arity}] = struct{}{}
			compTerms = append(compTerms, tid)
		}
	}
	slices.Sort(baseVars)
	ops := make([]certOpKey, 0, len(opSet))
	for k := range opSet {
		ops = append(ops, k)
	}
	slices.SortFunc(ops, func(a, b certOpKey) int {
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
	ruleIDs := make([]uint32, 0, len(usedRule))
	for rid := range usedRule {
		ruleIDs = append(ruleIDs, rid)
	}
	slices.Sort(ruleIDs)

	var b strings.Builder
	b.WriteString("set_option autoImplicit false\n")
	fmt.Fprintf(&b, "namespace %s\n", namespace)
	fmt.Fprintf(&b, "theorem %s\n", theoremName)
	for _, okKey := range ops {
		sig := make([]string, int(okKey.arity)+1)
		for i := range sig {
			sig[i] = "BitVec 32"
		}
		fmt.Fprintf(&b, "    (op_%d_%d : %s)\n", okKey.op, okKey.arity, strings.Join(sig, " → "))
	}
	for _, tid := range baseVars {
		fmt.Fprintf(&b, "    (t_%d : BitVec 32)\n", tid)
	}
	b.WriteString("    :\n")

	writeTermDefs := func(indent string) {
		for _, tid := range termOrder {
			t := cert.Terms[tid]
			if !acyclicTerms {
				continue
			}
			if t.Arity == 0 && t.Op == CertOpConst32 {
				fmt.Fprintf(&b, "%slet t_%d : BitVec 32 := BitVec.ofNat 32 %d\n", indent, tid, t.ConstVal)
			} else if t.Arity > 0 {
				args := make([]string, t.Arity)
				for k := uint8(0); k < t.Arity; k++ {
					args[k] = "t_" + strconv.FormatUint(uint64(t.Args[k]), 10)
				}
				fmt.Fprintf(&b, "%slet t_%d : BitVec 32 := op_%d_%d %s\n",
					indent, tid, t.Op, t.Arity, strings.Join(args, " "))
			}
		}
	}
	writeTermDefs("    ")
	for _, rid := range ruleIDs {
		r := cert.Rules[rid]
		fmt.Fprintf(&b, "    (h_rule_%d : t_%d = t_%d) →\n", rid, r.LHS, r.RHS)
	}
	fmt.Fprintf(&b, "    t_%d = t_%d := by\n", cert.TargetLHS, cert.TargetRHS)
	var introNames []string
	if acyclicTerms {
		for _, tid := range termOrder {
			t := cert.Terms[tid]
			if (t.Arity == 0 && t.Op == CertOpConst32) || t.Arity > 0 {
				introNames = append(introNames, fmt.Sprintf("t_%d", tid))
			}
		}
	}
	for _, rid := range ruleIDs {
		introNames = append(introNames, fmt.Sprintf("h_rule_%d", rid))
	}
	if len(introNames) > 0 {
		fmt.Fprintf(&b, "  intro %s\n", strings.Join(introNames, " "))
	}

	for i, st := range cert.Steps {
		if !reachStep[i] {
			continue
		}
		fmt.Fprintf(&b, "  have h_s%d : t_%d = t_%d := by\n", i, st.LHS, st.RHS)
		switch st.Kind {
		case StepRefl:
			fmt.Fprintf(&b, "    exact Eq.refl t_%d\n", st.LHS)
		case StepSymm:
			b.WriteString("    apply Eq.symm\n")
			fmt.Fprintf(&b, "    exact h_s%d\n", st.SubA)
		case StepTrans:
			b.WriteString("    apply Eq.trans\n")
			fmt.Fprintf(&b, "    · exact h_s%d\n", st.SubA)
			fmt.Fprintf(&b, "    · exact h_s%d\n", st.SubB)
		case StepCong:
			tL := cert.Terms[st.LHS]
			opName := fmt.Sprintf("op_%d_%d", tL.Op, tL.Arity)
			switch tL.Arity {
			case 1:
				fmt.Fprintf(&b, "    apply congrArg %s\n", opName)
				fmt.Fprintf(&b, "    exact h_s%d\n", st.ChildSteps[0])
			case 2:
				b.WriteString("    apply congr\n")
				fmt.Fprintf(&b, "    · apply congrArg %s\n", opName)
				fmt.Fprintf(&b, "      exact h_s%d\n", st.ChildSteps[0])
				fmt.Fprintf(&b, "    · exact h_s%d\n", st.ChildSteps[1])
			case 3:
				b.WriteString("    apply congr\n")
				b.WriteString("    · apply congr\n")
				fmt.Fprintf(&b, "      · apply congrArg %s\n", opName)
				fmt.Fprintf(&b, "        exact h_s%d\n", st.ChildSteps[0])
				fmt.Fprintf(&b, "      · exact h_s%d\n", st.ChildSteps[1])
				fmt.Fprintf(&b, "    · exact h_s%d\n", st.ChildSteps[2])
			case 4:
				b.WriteString("    apply congr\n")
				b.WriteString("    · apply congr\n")
				b.WriteString("      · apply congr\n")
				fmt.Fprintf(&b, "        · apply congrArg %s\n", opName)
				fmt.Fprintf(&b, "          exact h_s%d\n", st.ChildSteps[0])
				fmt.Fprintf(&b, "        · exact h_s%d\n", st.ChildSteps[1])
				fmt.Fprintf(&b, "      · exact h_s%d\n", st.ChildSteps[2])
				fmt.Fprintf(&b, "    · exact h_s%d\n", st.ChildSteps[3])
			}
		case StepRuleApp:
			fmt.Fprintf(&b, "    exact h_rule_%d\n", st.RuleID)
		}
	}
	fmt.Fprintf(&b, "  exact h_s%d\n", nSteps-1)
	fmt.Fprintf(&b, "#print axioms %s.%s\n", namespace, theoremName)
	fmt.Fprintf(&b, "end %s\n", namespace)
	return b.String(), nil
}

// countNonEmptyLeanLOC counts non-blank, non-line-comment lines of Lean source.
func countNonEmptyLeanLOC(src string) int {
	n := 0
	for _, line := range strings.Split(src, "\n") {
		trimmed := strings.TrimSpace(line)
		if trimmed == "" || strings.HasPrefix(trimmed, "--") {
			continue
		}
		n++
	}
	return n
}

// MeasureLeanLOCCompression compares the non-empty Lean LOC of the reflected Pure-Init
// certificate (EmitPureInitLeanProof) against the equivalent unfolded step-by-step
// BitVec32 proof baseline (EmitUnfoldedLeanProofBaseline).
func MeasureLeanLOCCompression(cert MachCertV1) (compactLOC int, unfoldedLOC int, ratio float64) {
	compactSrc, err1 := EmitPureInitLeanProof(cert, "MachCertCompact", "cert_valid")
	if err1 != nil {
		return 0, 0, 0
	}
	unfoldedSrc, err2 := EmitUnfoldedLeanProofBaseline(cert, "MachCertUnfolded", "cert_unfolded")
	if err2 != nil {
		return 0, 0, 0
	}
	compactLOC = countNonEmptyLeanLOC(compactSrc)
	unfoldedLOC = countNonEmptyLeanLOC(unfoldedSrc)
	if compactLOC == 0 {
		return 0, unfoldedLOC, 0
	}
	return compactLOC, unfoldedLOC, float64(unfoldedLOC) / float64(compactLOC)
}

// isaCertBuilder is a helper for constructing valid, 100%-reachable 32-bit ISA rewrite certs.
type isaCertBuilder struct {
	terms     []CertTerm
	rules     []CertRewriteRule
	ruleNames []string
	steps     []CertStep
}

func (b *isaCertBuilder) addVar(id uint32) uint32 {
	idx := uint32(len(b.terms))
	b.terms = append(b.terms, CertTerm{Op: CertOpVar, Arity: 0, ConstVal: id})
	return idx
}

func (b *isaCertBuilder) addConst(v uint32) uint32 {
	idx := uint32(len(b.terms))
	b.terms = append(b.terms, CertTerm{Op: CertOpConst32, Arity: 0, ConstVal: v})
	return idx
}

func (b *isaCertBuilder) addApp(op uint16, args ...uint32) uint32 {
	var a [4]uint32
	for i := 0; i < len(args) && i < 4; i++ {
		a[i] = args[i]
	}
	idx := uint32(len(b.terms))
	b.terms = append(b.terms, CertTerm{Op: op, Arity: uint8(len(args)), Args: a})
	return idx
}

func (b *isaCertBuilder) addRule(lhs, rhs uint32, name string) uint32 {
	idx := uint32(len(b.rules))
	b.rules = append(b.rules, CertRewriteRule{LHS: lhs, RHS: rhs})
	b.ruleNames = append(b.ruleNames, name)
	return idx
}

func (b *isaCertBuilder) refl(t uint32) uint32 {
	idx := uint32(len(b.steps))
	b.steps = append(b.steps, CertStep{Kind: StepRefl, LHS: t, RHS: t})
	return idx
}

func (b *isaCertBuilder) symm(sub uint32) uint32 {
	prev := b.steps[sub]
	idx := uint32(len(b.steps))
	b.steps = append(b.steps, CertStep{Kind: StepSymm, LHS: prev.RHS, RHS: prev.LHS, SubA: sub})
	return idx
}

func (b *isaCertBuilder) trans(subA, subB uint32) uint32 {
	pa := b.steps[subA]
	pb := b.steps[subB]
	idx := uint32(len(b.steps))
	b.steps = append(b.steps, CertStep{Kind: StepTrans, LHS: pa.LHS, RHS: pb.RHS, SubA: subA, SubB: subB})
	return idx
}

func (b *isaCertBuilder) cong(lhs, rhs uint32, children ...uint32) uint32 {
	var ch [4]uint32
	for i := 0; i < len(children) && i < 4; i++ {
		ch[i] = children[i]
	}
	idx := uint32(len(b.steps))
	b.steps = append(b.steps, CertStep{Kind: StepCong, LHS: lhs, RHS: rhs, ChildSteps: ch})
	return idx
}

func (b *isaCertBuilder) ruleApp(ruleID uint32) uint32 {
	r := b.rules[ruleID]
	idx := uint32(len(b.steps))
	b.steps = append(b.steps, CertStep{Kind: StepRuleApp, LHS: r.LHS, RHS: r.RHS, RuleID: ruleID})
	return idx
}

// BuildBenchmarkISACert constructs a deterministic, realistic, multi-round 32-bit ISA
// rewrite certificate combining BLAKE2s Half-G ARX, SipHash Round-Lo, eBPF ALU32 shift-mask
// clamp, and constant-time select32 rewrites across 4 unrolled lanes. Every step, term, and
// rule flows into the final Quad32 target equality and exercises all 5 CertStepKinds.
func BuildBenchmarkISACert() MachCertV1 {
	b := &isaCertBuilder{}

	// Shared 32-bit architectural constants.
	cZero := b.addConst(0)
	cAllOnes := b.addConst(0xFFFFFFFF)
	c16 := b.addConst(16)
	c12 := b.addConst(12)
	c20 := b.addConst(20)
	c19 := b.addConst(19)
	c13 := b.addConst(13)
	c31 := b.addConst(31)

	// Shared register inputs.
	rA := b.addVar(0)
	rB := b.addVar(1)
	rC := b.addVar(2)
	rD := b.addVar(3)
	rX := b.addVar(4)
	rK := b.addVar(5)
	rMask := b.addVar(6)

	// Build 4 distinct cryptographic/OS ISA kernel rewrite chains (BLAKE2s, SipHash, eBPF, CtSelect)
	// with 3 unrolled lanes per kernel so the certificate naturally reaches ~140+ congruence-closure steps.
	laneRaw := make([]uint32, 4)
	laneSpec := make([]uint32, 4)
	laneStep := make([]uint32, 4)

	// Helper: prove BLAKE2s Half-G lane starting from (inA, inB, inC, inD, inX).
	buildBlake2sLane := func(inA, inB, inC, inD, inX uint32) (uint32, uint32, uint32) {
		ab := b.addApp(CertOpAdd32, inA, inB)
		aSpec := b.addApp(CertOpAdd32, ab, inX)
		aRaw := b.addApp(CertOpXor32, aSpec, cZero)
		rXor0 := b.addRule(aRaw, aSpec, "xor_zero_right")
		sA := b.ruleApp(rXor0) // aRaw = aSpec

		// d_raw = (((d ^ aRaw) & 0xFFFFFFFF) >> 16) | (((d ^ aRaw) & 0xFFFFFFFF) << 16)
		daRaw := b.addApp(CertOpXor32, inD, aRaw)
		daSpec := b.addApp(CertOpXor32, inD, aSpec)
		sReflD := b.refl(inD)
		sDa := b.cong(daRaw, daSpec, sReflD, sA) // daRaw = daSpec

		daMasked := b.addApp(CertOpAnd32, daRaw, cAllOnes)
		daMaskedMid := b.addApp(CertOpAnd32, daSpec, cAllOnes)
		sReflAll := b.refl(cAllOnes)
		sMaskCong := b.cong(daMasked, daMaskedMid, sDa, sReflAll)
		rAndAll := b.addRule(daMaskedMid, daSpec, "and_allones")
		sMaskDrop := b.ruleApp(rAndAll)
		sDaClean := b.trans(sMaskCong, sMaskDrop) // daMasked = daSpec

		shrRaw := b.addApp(CertOpShr32, daMasked, c16)
		shrMid := b.addApp(CertOpShr32, daSpec, c16)
		shlRaw := b.addApp(CertOpShl32, daMasked, c16)
		shlMid := b.addApp(CertOpShl32, daSpec, c16)
		sRefl16 := b.refl(c16)
		sShr := b.cong(shrRaw, shrMid, sDaClean, sRefl16)
		sShl := b.cong(shlRaw, shlMid, sDaClean, sRefl16)

		dRaw := b.addApp(CertOpOr32, shrRaw, shlRaw)
		dMid := b.addApp(CertOpOr32, shrMid, shlMid)
		dSpec := b.addApp(CertOpRotr32, daSpec, c16)
		sDOr := b.cong(dRaw, dMid, sShr, sShl)
		rRot16 := b.addRule(dMid, dSpec, "shift_or_to_rotr_16")
		sDRot := b.ruleApp(rRot16)
		sD := b.trans(sDOr, sDRot) // dRaw = dSpec

		// c_raw = (c + dRaw) + 0  ->  cSpec = c + dSpec
		cdRaw := b.addApp(CertOpAdd32, inC, dRaw)
		cSpec := b.addApp(CertOpAdd32, inC, dSpec)
		cRaw := b.addApp(CertOpAdd32, cdRaw, cZero)
		rAdd0 := b.addRule(cRaw, cdRaw, "add_zero_right")
		sC0 := b.ruleApp(rAdd0)
		sReflC := b.refl(inC)
		sC1 := b.cong(cdRaw, cSpec, sReflC, sD)
		sC := b.trans(sC0, sC1) // cRaw = cSpec

		// b_raw = ((b ^ cRaw) >> 12) | ((b ^ cRaw) << 20) -> rotr32(b ^ cSpec, 12)
		bcRaw := b.addApp(CertOpXor32, inB, cRaw)
		bcSpec := b.addApp(CertOpXor32, inB, cSpec)
		sReflB := b.refl(inB)
		sBc := b.cong(bcRaw, bcSpec, sReflB, sC)

		bShrRaw := b.addApp(CertOpShr32, bcRaw, c12)
		bShrMid := b.addApp(CertOpShr32, bcSpec, c12)
		bShlRaw := b.addApp(CertOpShl32, bcRaw, c20)
		bShlMid := b.addApp(CertOpShl32, bcSpec, c20)
		sRefl12 := b.refl(c12)
		sRefl20 := b.refl(c20)
		sBShr := b.cong(bShrRaw, bShrMid, sBc, sRefl12)
		sBShl := b.cong(bShlRaw, bShlMid, sBc, sRefl20)

		bRaw := b.addApp(CertOpOr32, bShrRaw, bShlRaw)
		bMid := b.addApp(CertOpOr32, bShrMid, bShlMid)
		bSpec := b.addApp(CertOpRotr32, bcSpec, c12)
		sBOr := b.cong(bRaw, bMid, sBShr, sBShl)
		rRot12 := b.addRule(bMid, bSpec, "shift_or_to_rotr_12")
		sBRot := b.ruleApp(rRot12)
		sB := b.trans(sBOr, sBRot) // bRaw = bSpec

		qRaw := b.addApp(CertOpQuad32, aRaw, bRaw, cRaw, dRaw)
		qSpec := b.addApp(CertOpQuad32, aSpec, bSpec, cSpec, dSpec)
		sQ := b.cong(qRaw, qSpec, sA, sB, sC, sD)
		return qRaw, qSpec, sQ
	}

	// Lane 0: 2 chained BLAKE2s Half-G ARX stages.
	b0Raw, b0Spec, sB0 := buildBlake2sLane(rA, rB, rC, rD, rX)
	b1Raw, b1Spec, sB1 := buildBlake2sLane(rC, rD, rA, rB, rX)
	laneRaw[0] = b.addApp(CertOpPair32, b0Raw, b1Raw)
	laneSpec[0] = b.addApp(CertOpPair32, b0Spec, b1Spec)
	laneStep[0] = b.cong(laneRaw[0], laneSpec[0], sB0, sB1)

	// Helper: prove SipHash Round-Lo lane starting from (v0, v1).
	buildSipHashLane := func(v0, v1 uint32) (uint32, uint32, uint32) {
		v0aSpec := b.addApp(CertOpAdd32, v0, v1)
		v0aRaw := b.addApp(CertOpAdd32, v0aSpec, cZero)
		rAdd0 := b.addRule(v0aRaw, v0aSpec, "add_zero_right")
		sV0a := b.ruleApp(rAdd0)

		shR := b.addApp(CertOpShr32, v1, c19)
		shL := b.addApp(CertOpShl32, v1, c13)
		rotRaw := b.addApp(CertOpOr32, shR, shL)
		rotSpec := b.addApp(CertOpRotr32, v1, c19)
		rRot19 := b.addRule(rotRaw, rotSpec, "shift_or_to_rotr_19")
		sRot := b.ruleApp(rRot19)

		// Double-XOR self-cancel: ((rotRaw ^ v0aRaw) ^ v0aRaw) ^ v0aRaw -> rotSpec ^ v0aSpec
		x1Raw := b.addApp(CertOpXor32, rotRaw, v0aRaw)
		x2Raw := b.addApp(CertOpXor32, x1Raw, v0aRaw)
		v1Raw := b.addApp(CertOpXor32, x2Raw, v0aRaw)
		rXorCancel := b.addRule(v1Raw, x1Raw, "xor_self_cancel")
		sCancel := b.ruleApp(rXorCancel)
		v1Spec := b.addApp(CertOpXor32, rotSpec, v0aSpec)
		sX1Cong := b.cong(x1Raw, v1Spec, sRot, sV0a)
		sV1 := b.trans(sCancel, sX1Cong)

		// v0_raw = ((v0aRaw & 0xFFFFFFFF) >> 16) | ((v0aRaw & 0xFFFFFFFF) << 16) -> rotr32(v0aSpec, 16)
		mRaw := b.addApp(CertOpAnd32, v0aRaw, cAllOnes)
		mMid := b.addApp(CertOpAnd32, v0aSpec, cAllOnes)
		sReflAll := b.refl(cAllOnes)
		sMCong := b.cong(mRaw, mMid, sV0a, sReflAll)
		rAndAll := b.addRule(mMid, v0aSpec, "and_allones")
		sMDrop := b.ruleApp(rAndAll)
		sMClean := b.trans(sMCong, sMDrop)

		s0R := b.addApp(CertOpShr32, mRaw, c16)
		s0RMid := b.addApp(CertOpShr32, v0aSpec, c16)
		s0L := b.addApp(CertOpShl32, mRaw, c16)
		s0LMid := b.addApp(CertOpShl32, v0aSpec, c16)
		sRefl16 := b.refl(c16)
		sS0R := b.cong(s0R, s0RMid, sMClean, sRefl16)
		sS0L := b.cong(s0L, s0LMid, sMClean, sRefl16)
		v0Raw := b.addApp(CertOpOr32, s0R, s0L)
		v0Mid := b.addApp(CertOpOr32, s0RMid, s0LMid)
		v0Spec := b.addApp(CertOpRotr32, v0aSpec, c16)
		sV0Or := b.cong(v0Raw, v0Mid, sS0R, sS0L)
		rRot16 := b.addRule(v0Mid, v0Spec, "shift_or_to_rotr_16")
		sV0Rot := b.ruleApp(rRot16)
		sV0 := b.trans(sV0Or, sV0Rot)

		pRaw := b.addApp(CertOpPair32, v0Raw, v1Raw)
		pSpec := b.addApp(CertOpPair32, v0Spec, v1Spec)
		sP := b.cong(pRaw, pSpec, sV0, sV1)
		return pRaw, pSpec, sP
	}

	// Lane 1: 2 chained SipHash Round-Lo stages.
	s0Raw, s0Spec, sS0 := buildSipHashLane(rA, rB)
	s1Raw, s1Spec, sS1 := buildSipHashLane(rC, rD)
	laneRaw[1] = b.addApp(CertOpPair32, s0Raw, s1Raw)
	laneSpec[1] = b.addApp(CertOpPair32, s0Spec, s1Spec)
	laneStep[1] = b.cong(laneRaw[1], laneSpec[1], sS0, sS1)

	// Helper: prove eBPF ALU32 shift-mask clamp lane (demonstrating StepSymm too).
	buildEbpfLane := func(vx, vk, vm uint32) (uint32, uint32, uint32) {
		xMasked := b.addApp(CertOpAnd32, vx, cAllOnes)
		rAndAll := b.addRule(vx, xMasked, "and_allones_rev")
		sRev := b.ruleApp(rAndAll)
		sXClean := b.symm(sRev) // StepSymm: xMasked = vx

		kClamp := b.addApp(CertOpAnd32, vk, c31)
		sReflK := b.refl(kClamp)
		shRaw := b.addApp(CertOpShr32, xMasked, kClamp)
		shSpec := b.addApp(CertOpShr32, vx, kClamp)
		sSh := b.cong(shRaw, shSpec, sXClean, sReflK)

		m1Raw := b.addApp(CertOpAnd32, shRaw, vm)
		m1Spec := b.addApp(CertOpAnd32, shSpec, vm)
		sReflM := b.refl(vm)
		sM1 := b.cong(m1Raw, m1Spec, sSh, sReflM)

		m2Raw := b.addApp(CertOpAnd32, m1Raw, vm)
		rRedund := b.addRule(m2Raw, m1Raw, "redundant_and_mask")
		sDrop := b.ruleApp(rRedund)
		sEbpf := b.trans(sDrop, sM1)
		return m2Raw, m1Spec, sEbpf
	}

	// Lane 2: 3 eBPF ALU32 shift-mask lanes packed into a 3-ary / pair tree.
	e0Raw, e0Spec, sE0 := buildEbpfLane(rX, rK, rMask)
	e1Raw, e1Spec, sE1 := buildEbpfLane(rA, rK, rMask)
	e2Raw, e2Spec, sE2 := buildEbpfLane(rB, rK, rMask)
	ePairRaw := b.addApp(CertOpPair32, e0Raw, e1Raw)
	ePairSpec := b.addApp(CertOpPair32, e0Spec, e1Spec)
	sEPair := b.cong(ePairRaw, ePairSpec, sE0, sE1)
	laneRaw[2] = b.addApp(CertOpPair32, ePairRaw, e2Raw)
	laneSpec[2] = b.addApp(CertOpPair32, ePairSpec, e2Spec)
	laneStep[2] = b.cong(laneRaw[2], laneSpec[2], sEPair, sE2)

	// Helper: prove constant-time select32 + unary Not32 congruence (arity 1!).
	buildCtSelectLane := func(va, vb uint32) (uint32, uint32, uint32) {
		// sel0 = ((0 & va) | ((0 ^ 0xFFFFFFFF) & vb)) ^ 0 -> vb
		zAndA := b.addApp(CertOpAnd32, cZero, va)
		notZ := b.addApp(CertOpXor32, cZero, cAllOnes)
		nzAndB := b.addApp(CertOpAnd32, notZ, vb)
		sel0Core := b.addApp(CertOpOr32, zAndA, nzAndB)
		sel0Raw := b.addApp(CertOpXor32, sel0Core, cZero)
		rXor0 := b.addRule(sel0Raw, sel0Core, "xor_zero_right")
		s0a := b.ruleApp(rXor0)
		rSel0 := b.addRule(sel0Core, vb, "ct_select_zero")
		s0b := b.ruleApp(rSel0)
		s0 := b.trans(s0a, s0b)

		// sel1 = ((0xFFFFFFFF & va) | ((0xFFFFFFFF ^ 0xFFFFFFFF) & vb)) + 0 -> va
		oAndA := b.addApp(CertOpAnd32, cAllOnes, va)
		notO := b.addApp(CertOpXor32, cAllOnes, cAllOnes)
		noAndB := b.addApp(CertOpAnd32, notO, vb)
		sel1Core := b.addApp(CertOpOr32, oAndA, noAndB)
		sel1Raw := b.addApp(CertOpAdd32, sel1Core, cZero)
		rAdd0 := b.addRule(sel1Raw, sel1Core, "add_zero_right")
		s1a := b.ruleApp(rAdd0)
		rSel1 := b.addRule(sel1Core, va, "ct_select_allones")
		s1b := b.ruleApp(rSel1)
		s1 := b.trans(s1a, s1b)

		// Unary Not32 congruence step (arity = 1) on sel0 and sel1.
		n0Raw := b.addApp(CertOpNot32, sel0Raw)
		n0Spec := b.addApp(CertOpNot32, vb)
		sN0 := b.cong(n0Raw, n0Spec, s0)

		n1Raw := b.addApp(CertOpNot32, sel1Raw)
		n1Spec := b.addApp(CertOpNot32, va)
		sN1 := b.cong(n1Raw, n1Spec, s1)

		pRaw := b.addApp(CertOpPair32, n0Raw, n1Raw)
		pSpec := b.addApp(CertOpPair32, n0Spec, n1Spec)
		sP := b.cong(pRaw, pSpec, sN0, sN1)
		return pRaw, pSpec, sP
	}

	// Lane 3: 2 chained CtSelect32 + unary Not32 lanes.
	c0Raw, c0Spec, sC0 := buildCtSelectLane(rA, rB)
	c1Raw, c1Spec, sC1 := buildCtSelectLane(rC, rD)
	laneRaw[3] = b.addApp(CertOpPair32, c0Raw, c1Raw)
	laneSpec[3] = b.addApp(CertOpPair32, c0Spec, c1Spec)
	laneStep[3] = b.cong(laneRaw[3], laneSpec[3], sC0, sC1)

	// Final 4-way Quad32 bundle joining all 4 kernel lanes.
	rootRaw := b.addApp(CertOpQuad32, laneRaw[0], laneRaw[1], laneRaw[2], laneRaw[3])
	rootSpec := b.addApp(CertOpQuad32, laneSpec[0], laneSpec[1], laneSpec[2], laneSpec[3])
	b.cong(rootRaw, rootSpec, laneStep[0], laneStep[1], laneStep[2], laneStep[3])

	cert := MachCertV1{
		Schema:         MachCertSchemaV1,
		PCABLevel:      PCABLevel2,
		PCABLevelLabel: PCABLevel2Label,
		Terms:          b.terms,
		Rules:          b.rules,
		RuleNames:      b.ruleNames,
		Steps:          b.steps,
		TargetLHS:      rootRaw,
		TargetRHS:      rootSpec,
	}
	payloadBytes, err := CanonicalCertPayloadBytes(cert)
	if err == nil {
		cert.PCABL2Digest = ComputePCABLevel2DigestHex(payloadBytes)
	}
	return cert
}
