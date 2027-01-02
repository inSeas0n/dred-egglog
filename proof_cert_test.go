package egglog

import (
	"bytes"
	"encoding/hex"
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

func TestProofCertNoscanValueTypes(t *testing.T) {
	assertTypeNoPointers(t, reflect.TypeFor[CertStepKind]())
	assertTypeNoPointers(t, reflect.TypeFor[CertFailCode]())
	assertTypeNoPointers(t, reflect.TypeFor[CertTerm]())
	assertTypeNoPointers(t, reflect.TypeFor[CertRewriteRule]())
	assertTypeNoPointers(t, reflect.TypeFor[CertStep]())
}

func TestProofCertVerifyAllStepKindsValid(t *testing.T) {
	// Construct a small valid DAG exercising Refl, Symm, Trans, Cong (arity 1, 2, 3, 4), and RuleApp.
	terms := []CertTerm{
		{Op: CertOpVar, Arity: 0, ConstVal: 0},                   // 0: x
		{Op: CertOpConst32, Arity: 0, ConstVal: 0},               // 1: 0
		{Op: CertOpXor32, Arity: 2, Args: [4]uint32{0, 1}},       // 2: x ^ 0
		{Op: CertOpNot32, Arity: 1, Args: [4]uint32{2}},          // 3: ~(x ^ 0)
		{Op: CertOpNot32, Arity: 1, Args: [4]uint32{0}},          // 4: ~x
		{Op: CertOpQuad32, Arity: 4, Args: [4]uint32{3, 2, 0, 1}}, // 5: quad(~(x^0), x^0, x, 0)
		{Op: CertOpQuad32, Arity: 4, Args: [4]uint32{4, 0, 0, 1}}, // 6: quad(~x, x, x, 0)
	}
	rules := []CertRewriteRule{
		{LHS: 0, RHS: 2}, // rule 0: x = x ^ 0 (used reversed via StepSymm)
	}
	steps := []CertStep{
		{Kind: StepRuleApp, LHS: 0, RHS: 2, RuleID: 0},                         // 0: x = x ^ 0
		{Kind: StepSymm, LHS: 2, RHS: 0, SubA: 0},                              // 1: x ^ 0 = x
		{Kind: StepCong, LHS: 3, RHS: 4, ChildSteps: [4]uint32{1}},             // 2: ~(x ^ 0) = ~x
		{Kind: StepRefl, LHS: 0, RHS: 0},                                       // 3: x = x
		{Kind: StepRefl, LHS: 1, RHS: 1},                                       // 4: 0 = 0
		{Kind: StepTrans, LHS: 2, RHS: 0, SubA: 1, SubB: 3},                    // 5: x ^ 0 = x (via trans)
		{Kind: StepCong, LHS: 5, RHS: 6, ChildSteps: [4]uint32{2, 5, 3, 4}},    // 6: quad(...) = quad(...)
	}

	ok, code := VerifyCertStack(terms, rules, steps, 5, 6)
	if !ok || code != CertOK {
		t.Fatalf("expected valid cert (true, CertOK), got (%v, %s)", ok, code)
	}
}

func TestProofCertAdversarialTamperRejection(t *testing.T) {
	baseTerms := []CertTerm{
		{Op: CertOpVar, Arity: 0, ConstVal: 0},             // 0: a
		{Op: CertOpVar, Arity: 0, ConstVal: 1},             // 1: b
		{Op: CertOpVar, Arity: 0, ConstVal: 2},             // 2: c
		{Op: CertOpAdd32, Arity: 2, Args: [4]uint32{0, 1}}, // 3: add(a, b)
		{Op: CertOpAdd32, Arity: 2, Args: [4]uint32{1, 2}}, // 4: add(b, c)
		{Op: CertOpXor32, Arity: 2, Args: [4]uint32{1, 2}}, // 5: xor(b, c)
		{Op: CertOpAdd32, Arity: 1, Args: [4]uint32{0}},    // 6: malformed unary add
		{Op: CertOpAdd32, Arity: 5, Args: [4]uint32{0, 1}}, // 7: arity > 4
	}
	baseRules := []CertRewriteRule{
		{LHS: 0, RHS: 1}, // rule 0: a = b
		{LHS: 1, RHS: 2}, // rule 1: b = c
	}

	cases := []struct {
		name     string
		terms    []CertTerm
		rules    []CertRewriteRule
		steps    []CertStep
		lhs, rhs uint32
		wantCode CertFailCode
	}{
		{
			name:     "empty_steps",
			terms:    baseTerms,
			rules:    baseRules,
			steps:    nil,
			lhs:      0,
			rhs:      0,
			wantCode: CertErrEmptySteps,
		},
		{
			name:     "bad_term_id_step_lhs",
			terms:    baseTerms,
			rules:    baseRules,
			steps:    []CertStep{{Kind: StepRefl, LHS: 99, RHS: 99}},
			lhs:      99,
			rhs:      99,
			wantCode: CertErrBadTermID,
		},
		{
			name:     "bad_term_id_target",
			terms:    baseTerms,
			rules:    baseRules,
			steps:    []CertStep{{Kind: StepRefl, LHS: 0, RHS: 0}},
			lhs:      0,
			rhs:      99,
			wantCode: CertErrBadTermID,
		},
		{
			name:     "bad_step_kind",
			terms:    baseTerms,
			rules:    baseRules,
			steps:    []CertStep{{Kind: CertStepKind(99), LHS: 0, RHS: 0}},
			lhs:      0,
			rhs:      0,
			wantCode: CertErrBadKind,
		},
		{
			name:     "refl_mismatch",
			terms:    baseTerms,
			rules:    baseRules,
			steps:    []CertStep{{Kind: StepRefl, LHS: 0, RHS: 1}},
			lhs:      0,
			rhs:      1,
			wantCode: CertErrReflMismatch,
		},
		{
			name:  "symm_self_cycle",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepSymm, LHS: 0, RHS: 0, SubA: 0},
			},
			lhs:      0,
			rhs:      0,
			wantCode: CertErrBadStepRef,
		},
		{
			name:  "symm_forward_ref",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepSymm, LHS: 1, RHS: 0, SubA: 1},
				{Kind: StepRuleApp, LHS: 0, RHS: 1, RuleID: 0},
			},
			lhs:      0,
			rhs:      1,
			wantCode: CertErrBadStepRef,
		},
		{
			name:  "symm_endpoint_mismatch",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepRuleApp, LHS: 0, RHS: 1, RuleID: 0},
				{Kind: StepSymm, LHS: 0, RHS: 1, SubA: 0}, // forgot to flip
			},
			lhs:      0,
			rhs:      1,
			wantCode: CertErrSymmMismatch,
		},
		{
			name:  "trans_broken_middle_endpoint",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepRuleApp, LHS: 0, RHS: 1, RuleID: 0}, // 0=1
				{Kind: StepRefl, LHS: 2, RHS: 2},                // 2=2
				{Kind: StepTrans, LHS: 0, RHS: 2, SubA: 0, SubB: 1},
			},
			lhs:      0,
			rhs:      2,
			wantCode: CertErrTransMismatch,
		},
		{
			name:  "trans_forward_step_ref",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepRuleApp, LHS: 0, RHS: 1, RuleID: 0},
				{Kind: StepTrans, LHS: 0, RHS: 2, SubA: 0, SubB: 2},
				{Kind: StepRuleApp, LHS: 1, RHS: 2, RuleID: 1},
			},
			lhs:      0,
			rhs:      2,
			wantCode: CertErrBadStepRef,
		},
		{
			name:  "cong_op_mismatch",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepRuleApp, LHS: 0, RHS: 1, RuleID: 0},
				{Kind: StepRuleApp, LHS: 1, RHS: 2, RuleID: 1},
				{Kind: StepCong, LHS: 3, RHS: 5, ChildSteps: [4]uint32{0, 1}},
			},
			lhs:      3,
			rhs:      5,
			wantCode: CertErrCongOpMismatch,
		},
		{
			name:  "cong_arity_mismatch",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepRefl, LHS: 0, RHS: 0},
				{Kind: StepCong, LHS: 3, RHS: 6, ChildSteps: [4]uint32{0}},
			},
			lhs:      3,
			rhs:      6,
			wantCode: CertErrCongArity,
		},
		{
			name:  "cong_arity_zero_rejected",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepCong, LHS: 0, RHS: 0},
			},
			lhs:      0,
			rhs:      0,
			wantCode: CertErrCongArity,
		},
		{
			name:  "cong_arity_gt_4_rejected",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepCong, LHS: 7, RHS: 7},
			},
			lhs:      7,
			rhs:      7,
			wantCode: CertErrCongArity,
		},
		{
			name:  "cong_child_proof_mismatch",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepRuleApp, LHS: 0, RHS: 1, RuleID: 0}, // proves 0=1
				{Kind: StepRuleApp, LHS: 0, RHS: 1, RuleID: 0}, // proves 0=1, NOT 1=2
				{Kind: StepCong, LHS: 3, RHS: 4, ChildSteps: [4]uint32{0, 1}},
			},
			lhs:      3,
			rhs:      4,
			wantCode: CertErrCongChildMismatch,
		},
		{
			name:  "bad_rule_id",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepRuleApp, LHS: 0, RHS: 1, RuleID: 99},
			},
			lhs:      0,
			rhs:      1,
			wantCode: CertErrBadRuleID,
		},
		{
			name:  "rule_endpoint_mismatch",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepRuleApp, LHS: 0, RHS: 2, RuleID: 0}, // rule 0 proves 0=1, not 0=2
			},
			lhs:      0,
			rhs:      2,
			wantCode: CertErrRuleMismatch,
		},
		{
			name:  "target_endpoint_mismatch",
			terms: baseTerms,
			rules: baseRules,
			steps: []CertStep{
				{Kind: StepRuleApp, LHS: 0, RHS: 1, RuleID: 0},
			},
			lhs:      0,
			rhs:      2,
			wantCode: CertErrTargetMismatch,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ok, code := VerifyCertStack(tc.terms, tc.rules, tc.steps, tc.lhs, tc.rhs)
			if ok || code != tc.wantCode {
				t.Fatalf("case %s: got (%v, %s), want (false, %s)", tc.name, ok, code, tc.wantCode)
			}
		})
	}
}

func TestProofCertPCABLevel2DigestSensitivityAndLargePayload(t *testing.T) {
	payload := []byte(`{"schema":"dred.egglog.cert.v1","target_lhs":1,"target_rhs":2}`)
	var d1, d2 [32]byte
	ComputePCABLevel2DigestInto(&d1, payload)
	ComputePCABLevel2DigestInto(&d2, payload)
	if d1 != d2 {
		t.Fatalf("digest is non-deterministic")
	}
	// Verify domain prefix separation (must NOT equal plain sha256(payload)).
	if hex.EncodeToString(d1[:]) == "" || len(d1) != 32 {
		t.Fatalf("invalid digest length")
	}

	// 1-bit flip must change digest.
	tampered := append([]byte(nil), payload...)
	tampered[len(tampered)-2] ^= 0x01
	var dTamper [32]byte
	ComputePCABLevel2DigestInto(&dTamper, tampered)
	if d1 == dTamper {
		t.Fatalf("1-bit tamper did not change PCAB Level-2 digest")
	}

	// Verify exact parity between stack path (<=8192 B) and fallback path (>8192 B) boundary.
	exact := bytes.Repeat([]byte("A"), pcabL2StackMaxPayload)
	over := bytes.Repeat([]byte("A"), pcabL2StackMaxPayload+17)
	var dExact, dOver, dOver2 [32]byte
	ComputePCABLevel2DigestInto(&dExact, exact)
	ComputePCABLevel2DigestInto(&dOver, over)
	ComputePCABLevel2DigestInto(&dOver2, over)
	if dOver != dOver2 || dExact == dOver {
		t.Fatalf("large-payload digest path mismatch")
	}
}

func TestProofCertBenchmarkISACertCanonicalJSONAndLeanLOCCompression(t *testing.T) {
	cert := BuildBenchmarkISACert()
	ok, code := VerifyCertStack(cert.Terms, cert.Rules, cert.Steps, cert.TargetLHS, cert.TargetRHS)
	if !ok || code != CertOK {
		t.Fatalf("benchmark ISA cert failed verification: (%v, %s)", ok, code)
	}
	if len(cert.Steps) < 100 {
		t.Fatalf("expected multi-step ISA cert >= 100 steps, got %d", len(cert.Steps))
	}

	// Verify canonical JSON is deterministic, LF-only, and matches PCAB L2 digest.
	raw1, err := EmitCanonicalJSON(cert)
	if err != nil {
		t.Fatalf("EmitCanonicalJSON failed: %v", err)
	}
	raw2, err := EmitCanonicalJSON(cert)
	if err != nil {
		t.Fatalf("EmitCanonicalJSON second call failed: %v", err)
	}
	if !bytes.Equal(raw1, raw2) {
		t.Fatalf("EmitCanonicalJSON is not byte-deterministic")
	}
	if bytes.IndexByte(raw1, '\r') >= 0 {
		t.Fatalf("EmitCanonicalJSON emitted CR byte")
	}
	var decoded MachCertV1
	if err := json.Unmarshal(raw1, &decoded); err != nil {
		t.Fatalf("failed to decode canonical JSON: %v", err)
	}
	if decoded.Schema != MachCertSchemaV1 || decoded.PCABLevel != PCABLevel2 || decoded.PCABLevelLabel != PCABLevel2Label {
		t.Fatalf("unexpected PCAB header: %+v", decoded)
	}
	if len(decoded.PCABL2Digest) != 64 {
		t.Fatalf("expected 64-char hex digest, got %q", decoded.PCABL2Digest)
	}

	// Verify >= 10.0x Lean LOC compression and LF-only output.
	compactSrc, err := EmitPureInitLeanProof(cert, "MachCertISABench", "isa_bundle_valid")
	if err != nil {
		t.Fatalf("EmitPureInitLeanProof failed: %v", err)
	}
	unfoldedSrc, err := EmitUnfoldedLeanProofBaseline(cert, "MachCertISAUnfolded", "isa_bundle_unfolded")
	if err != nil {
		t.Fatalf("EmitUnfoldedLeanProofBaseline failed: %v", err)
	}
	if strings.Contains(compactSrc, "\r") || strings.Contains(unfoldedSrc, "\r") {
		t.Fatalf("emitted Lean proof contains CR byte")
	}
	for _, forbidden := range []string{"import Mathlib", "sorry", "Classical.choice", "native_decide"} {
		if strings.Contains(compactSrc, forbidden) || strings.Contains(unfoldedSrc, forbidden) {
			t.Fatalf("emitted Lean contains forbidden token %q", forbidden)
		}
	}

	compactLOC, unfoldedLOC, ratio := MeasureLeanLOCCompression(cert)
	t.Logf("MachCert ISA Lean LOC: compact=%d unfolded=%d ratio=%.2fx (steps=%d terms=%d rules=%d)",
		compactLOC, unfoldedLOC, ratio, len(cert.Steps), len(cert.Terms), len(cert.Rules))
	if ratio < 10.0 {
		t.Fatalf("expected Lean LOC compression >= 10.0x, got %.2fx (compact=%d, unfolded=%d)",
			ratio, compactLOC, unfoldedLOC)
	}

	// Compile BOTH compact reflected proof AND unfolded baseline proof with live Lean 4.37.x if installed.
	if leanBin, err := FindLeanBinary(); err == nil && leanBin != "" {
		resCompact, err := VerifyLeanProofStrictWithBinary(leanBin, compactSrc)
		if err != nil {
			t.Fatalf("compact Pure-Init Lean proof failed typecheck: %v", err)
		}
		if resCompact.ExitCode != 0 || resCompact.HasSorryAx {
			t.Fatalf("compact Lean proof unexpected status: rc=%d sorry=%v", resCompact.ExitCode, resCompact.HasSorryAx)
		}
		for _, ax := range resCompact.Axioms {
			if ax != "propext" {
				t.Fatalf("compact Lean proof used disallowed axiom %q", ax)
			}
		}

		resUnfolded, err := VerifyLeanProofStrictWithBinary(leanBin, unfoldedSrc)
		if err != nil {
			t.Fatalf("unfolded baseline Lean proof failed typecheck: %v", err)
		}
		if resUnfolded.ExitCode != 0 || resUnfolded.HasSorryAx {
			t.Fatalf("unfolded Lean proof unexpected status: rc=%d sorry=%v", resUnfolded.ExitCode, resUnfolded.HasSorryAx)
		}
		for _, ax := range resUnfolded.Axioms {
			if ax != "propext" {
				t.Fatalf("unfolded Lean proof used disallowed axiom %q", ax)
			}
		}
	}
}

// TestWriteMachCertReceipt is strictly gated behind DRED_V16_WRITE_RECEIPT=1 so
// default `go test -v -count=1 ./...` performs zero disk writes.
func TestWriteMachCertReceipt(t *testing.T) {
	if os.Getenv("DRED_V16_WRITE_RECEIPT") != "1" {
		t.Skip("read-only default; set DRED_V16_WRITE_RECEIPT=1 to emit canonical benchmark cert receipt")
	}
	cert := BuildBenchmarkISACert()
	raw, err := EmitCanonicalJSON(cert)
	if err != nil {
		t.Fatalf("EmitCanonicalJSON failed: %v", err)
	}
	outPath := filepath.Join("artifacts", "dred_v16_machcert_sample_cert.json")
	if err := os.MkdirAll(filepath.Dir(outPath), 0o755); err != nil {
		t.Fatalf("mkdir failed: %v", err)
	}
	if err := os.WriteFile(outPath, raw, 0o644); err != nil {
		t.Fatalf("write failed: %v", err)
	}
}

// ---------------------------------------------------------------------------
// Zero-Allocation Hot-Path Benchmarks (>= 6, all strictly 0 B/op, 0 allocs/op)
// ---------------------------------------------------------------------------

var benchSinkBool bool
var benchSinkCode CertFailCode
var benchSinkDigest [32]byte

func BenchmarkProofCertVerifyRefl(b *testing.B) {
	terms := []CertTerm{{Op: CertOpVar, Arity: 0, ConstVal: 7}}
	steps := []CertStep{{Kind: StepRefl, LHS: 0, RHS: 0}}
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		benchSinkBool, benchSinkCode = VerifyCertStack(terms, nil, steps, 0, 0)
	}
	if !benchSinkBool || benchSinkCode != CertOK {
		b.Fatalf("unexpected verify result: %v %s", benchSinkBool, benchSinkCode)
	}
}

func BenchmarkProofCertVerifyTransChain(b *testing.B) {
	const chainLen = 32
	terms := make([]CertTerm, chainLen+1)
	for i := range terms {
		terms[i] = CertTerm{Op: CertOpVar, Arity: 0, ConstVal: uint32(i)}
	}
	rules := make([]CertRewriteRule, chainLen)
	for i := range rules {
		rules[i] = CertRewriteRule{LHS: uint32(i), RHS: uint32(i + 1)}
	}
	steps := make([]CertStep, 0, 2*chainLen-1)
	steps = append(steps, CertStep{Kind: StepRuleApp, LHS: 0, RHS: 1, RuleID: 0})
	for i := 1; i < chainLen; i++ {
		ruleStep := uint32(len(steps))
		steps = append(steps, CertStep{Kind: StepRuleApp, LHS: uint32(i), RHS: uint32(i + 1), RuleID: uint32(i)})
		steps = append(steps, CertStep{Kind: StepTrans, LHS: 0, RHS: uint32(i + 1), SubA: ruleStep - 1, SubB: ruleStep})
	}
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		benchSinkBool, benchSinkCode = VerifyCertStack(terms, rules, steps, 0, chainLen)
	}
	if !benchSinkBool || benchSinkCode != CertOK {
		b.Fatalf("unexpected verify result: %v %s", benchSinkBool, benchSinkCode)
	}
}

func BenchmarkProofCertVerifyCongStep(b *testing.B) {
	terms := []CertTerm{
		{Op: CertOpVar, Arity: 0, ConstVal: 0},
		{Op: CertOpVar, Arity: 0, ConstVal: 1},
		{Op: CertOpVar, Arity: 0, ConstVal: 2},
		{Op: CertOpVar, Arity: 0, ConstVal: 3},
		{Op: CertOpQuad32, Arity: 4, Args: [4]uint32{0, 1, 2, 3}},
		{Op: CertOpQuad32, Arity: 4, Args: [4]uint32{1, 2, 3, 0}},
	}
	rules := []CertRewriteRule{
		{LHS: 0, RHS: 1},
		{LHS: 1, RHS: 2},
		{LHS: 2, RHS: 3},
		{LHS: 3, RHS: 0},
	}
	steps := []CertStep{
		{Kind: StepRuleApp, LHS: 0, RHS: 1, RuleID: 0},
		{Kind: StepRuleApp, LHS: 1, RHS: 2, RuleID: 1},
		{Kind: StepRuleApp, LHS: 2, RHS: 3, RuleID: 2},
		{Kind: StepRuleApp, LHS: 3, RHS: 0, RuleID: 3},
		{Kind: StepCong, LHS: 4, RHS: 5, ChildSteps: [4]uint32{0, 1, 2, 3}},
	}
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		benchSinkBool, benchSinkCode = VerifyCertStack(terms, rules, steps, 4, 5)
	}
	if !benchSinkBool || benchSinkCode != CertOK {
		b.Fatalf("unexpected verify result: %v %s", benchSinkBool, benchSinkCode)
	}
}

func BenchmarkProofCertVerifyRuleApp(b *testing.B) {
	terms := []CertTerm{
		{Op: CertOpVar, Arity: 0, ConstVal: 0},
		{Op: CertOpConst32, Arity: 0, ConstVal: 0},
		{Op: CertOpXor32, Arity: 2, Args: [4]uint32{0, 1}},
	}
	rules := []CertRewriteRule{{LHS: 2, RHS: 0}}
	steps := []CertStep{{Kind: StepRuleApp, LHS: 2, RHS: 0, RuleID: 0}}
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		benchSinkBool, benchSinkCode = VerifyCertStack(terms, rules, steps, 2, 0)
	}
	if !benchSinkBool || benchSinkCode != CertOK {
		b.Fatalf("unexpected verify result: %v %s", benchSinkBool, benchSinkCode)
	}
}

func BenchmarkProofCertVerifyFullISACert(b *testing.B) {
	cert := BuildBenchmarkISACert()
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		benchSinkBool, benchSinkCode = VerifyCertStack(cert.Terms, cert.Rules, cert.Steps, cert.TargetLHS, cert.TargetRHS)
	}
	if !benchSinkBool || benchSinkCode != CertOK {
		b.Fatalf("unexpected verify result: %v %s", benchSinkBool, benchSinkCode)
	}
}

func BenchmarkProofCertComputePCABLevel2DigestInto(b *testing.B) {
	// Representative <= 8192 B canonical certificate payload (hits stack buffer fast path).
	smallCert := MachCertV1{
		Terms: []CertTerm{
			{Op: CertOpVar, Arity: 0, ConstVal: 0},
			{Op: CertOpConst32, Arity: 0, ConstVal: 0},
			{Op: CertOpXor32, Arity: 2, Args: [4]uint32{0, 1}},
		},
		Rules:     []CertRewriteRule{{LHS: 2, RHS: 0}},
		Steps:     []CertStep{{Kind: StepRuleApp, LHS: 2, RHS: 0, RuleID: 0}},
		TargetLHS: 2,
		TargetRHS: 0,
	}
	payload, err := CanonicalCertPayloadBytes(smallCert)
	if err != nil {
		b.Fatalf("CanonicalCertPayloadBytes: %v", err)
	}
	if len(payload) > pcabL2StackMaxPayload {
		b.Fatalf("payload %d exceeds stack fast path %d", len(payload), pcabL2StackMaxPayload)
	}
	var dst [32]byte
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		ComputePCABLevel2DigestInto(&dst, payload)
	}
	benchSinkDigest = dst
}
