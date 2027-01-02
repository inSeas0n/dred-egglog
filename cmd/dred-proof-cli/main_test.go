package main

import (
	"bytes"
	"context"
	"encoding/json"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	egglog "github.com/inSeas0n/dred-egglog"
)

func findExplicitLean437(t *testing.T) string {
	t.Helper()
	home, err := os.UserHomeDir()
	if err != nil || home == "" {
		return ""
	}
	for _, name := range []string{"lean.exe", "lean"} {
		cand := filepath.Join(home, ".elan", "toolchains", "leanprover--lean4---v4.37.0", "bin", name)
		if info, err := os.Stat(cand); err == nil && !info.IsDir() {
			return cand
		}
	}
	return ""
}

func runCLIForTest(t *testing.T, ctx context.Context, payload []byte) (int, Response, []byte) {
	t.Helper()
	var out bytes.Buffer
	rc := runCLI(ctx, bytes.NewReader(payload), &out)
	rawOut := out.Bytes()
	var resp Response
	if err := json.Unmarshal(rawOut, &resp); err != nil {
		t.Fatalf("CLI produced invalid JSON (rc=%d): %v\nraw=%q", rc, err, string(rawOut))
	}
	return rc, resp, rawOut
}

func verifyEmittedProofStrict(t *testing.T, label, proofLean string) {
	t.Helper()
	for _, forbidden := range []string{"import Mathlib", "sorry", "Classical.choice", "native_decide"} {
		if strings.Contains(proofLean, forbidden) {
			t.Fatalf("[%s] proof contains forbidden token %q:\n%s", label, forbidden, proofLean)
		}
	}
	res, err := egglog.VerifyLeanProofStrict(proofLean)
	if err != nil {
		t.Fatalf("[%s] live lean -DwarningAsError=true -Dwarn.sorry=true failed: %v\n--- LEAN ---\n%s", label, err, proofLean)
	}
	if res.ExitCode != 0 || res.HasSorryAx {
		t.Fatalf("[%s] unexpected lean status rc=%d hasSorryAx=%v axioms=%v", label, res.ExitCode, res.HasSorryAx, res.AxiomLines)
	}
	for _, ax := range res.Axioms {
		if ax != "propext" {
			t.Fatalf("[%s] disallowed axiom %q (want <= {propext})", label, ax)
		}
	}
	if lean437 := findExplicitLean437(t); lean437 != "" {
		res437, err := egglog.VerifyLeanProofStrictWithBinary(lean437, proofLean)
		if err != nil {
			t.Fatalf("[%s] explicit Lean 4.37.0 failed: %v\n--- LEAN ---\n%s", label, err, proofLean)
		}
		for _, ax := range res437.Axioms {
			if ax != "propext" {
				t.Fatalf("[%s] Lean 4.37.0 disallowed axiom %q", label, ax)
			}
		}
	}
}

func TestCLI_RoundTripExtractionAndLiveLean437(t *testing.T) {
	t.Run("SynthesizedExtraction_DRedExtract", func(t *testing.T) {
		req := `{
			"namespace": "CliSynthExtract",
			"theorem_name": "orig_eq_f_c_d",
			"max_steps": 100,
			"terms": [
				{"id": "a", "op": "const", "key": "a"},
				{"id": "b", "op": "const", "key": "b"},
				{"id": "c", "op": "const", "key": "c"},
				{"id": "d", "op": "const", "key": "d"},
				{"id": "ga", "op": "g", "args": ["a"]},
				{"id": "hb", "op": "h", "args": ["b"]},
				{"id": "orig", "op": "f", "args": ["ga", "hb"]}
			],
			"unions": [
				{"a": "ga", "b": "c"},
				{"a": "hb", "b": "d"}
			],
			"target": "orig"
		}`
		rc, resp, _ := runCLIForTest(t, context.Background(), []byte(req))
		if rc != 0 || !resp.OK {
			t.Fatalf("expected ok=true rc=0, got rc=%d resp=%+v", rc, resp)
		}
		if !resp.PureInit437 {
			t.Fatalf("expected pure_init_437=true")
		}
		if resp.ExtractedExpr != "(f c d)" || resp.ExtractedCost != 3 {
			t.Fatalf("unexpected extraction: expr=%q cost=%d", resp.ExtractedExpr, resp.ExtractedCost)
		}
		if resp.TermCount < 7 {
			t.Fatalf("expected term_count >= 7 (including synth_0), got %d", resp.TermCount)
		}
		if len(resp.DAGHash) != 64 {
			t.Fatalf("expected 64-char sha256 dag_hash, got %q", resp.DAGHash)
		}
		if !strings.Contains(resp.ProofLean, "synth_0") {
			t.Fatalf("expected synthesized synth_0 in emitted proof:\n%s", resp.ProofLean)
		}
		verifyEmittedProofStrict(t, "synth_extract", resp.ProofLean)
	})

	t.Run("PostRetractionZeroGhostExtraction", func(t *testing.T) {
		req := `{
			"namespace": "CliRetractExtract",
			"theorem_name": "fga_eq_fb_post_retract",
			"terms": [
				{"id": "a", "op": "const", "key": "a", "file": 1},
				{"id": "b", "op": "const", "key": "b", "file": 1},
				{"id": "ga", "op": "g", "args": ["a"], "file": 1},
				{"id": "fga", "op": "f", "args": ["ga"], "file": 1},
				{"id": "z", "op": "const", "key": "z", "file": 2}
			],
			"unions": [
				{"a": "ga", "b": "b", "file": 1},
				{"a": "fga", "b": "z", "file": 2}
			],
			"retracts": [2],
			"target": "fga"
		}`
		rc, resp, _ := runCLIForTest(t, context.Background(), []byte(req))
		if rc != 0 || !resp.OK {
			t.Fatalf("expected ok=true rc=0, got rc=%d resp=%+v", rc, resp)
		}
		if resp.ExtractedExpr != "(f b)" || resp.ExtractedCost != 2 {
			t.Fatalf("post-retract want (f b) cost 2, got %q cost %d", resp.ExtractedExpr, resp.ExtractedCost)
		}
		// Retracted shortcut fga = z (RawIDs 3, 4) must NOT appear as hypothesis!
		if strings.Contains(resp.ProofLean, "(ax_eq_3_4 :") {
			t.Fatalf("GHOST LEAK: retracted axiom ax_eq_3_4 declared as hypothesis:\n%s", resp.ProofLean)
		}
		verifyEmittedProofStrict(t, "retract_extract", resp.ProofLean)
	})

	t.Run("ExplainModeWithRuleAndRetraction", func(t *testing.T) {
		req := `{
			"mode": "explain",
			"namespace": "CliRuleExplain",
			"theorem_name": "inj_rule_eq",
			"terms": [
				{"id": "a", "op": "const", "key": "a", "file": 1},
				{"id": "b", "op": "const", "key": "b", "file": 1},
				{"id": "ia", "op": "inj", "args": ["a"], "file": 1},
				{"id": "ib", "op": "inj", "args": ["b"], "file": 1},
				{"id": "fa", "op": "f", "args": ["a"], "file": 1},
				{"id": "fb", "op": "f", "args": ["b"], "file": 1}
			],
			"rules": [
				{
					"name": "injective_inj",
					"body": [
						{"kind": "term", "op": "inj", "vars": [0, 1]},
						{"kind": "term", "op": "inj", "vars": [0, 2]}
					],
					"actions": [
						{"kind": "union", "vars": [1, 2]}
					]
				}
			],
			"unions": [
				{"a": "a", "b": "b", "file": 2},
				{"a": "ia", "b": "ib", "file": 1}
			],
			"retracts": [2],
			"target_a": "fa",
			"target_b": "fb"
		}`
		rc, resp, _ := runCLIForTest(t, context.Background(), []byte(req))
		if rc != 0 || !resp.OK {
			t.Fatalf("expected ok=true rc=0, got rc=%d resp=%+v", rc, resp)
		}
		if strings.Contains(resp.ProofLean, "(ax_eq_0_1 :") {
			t.Fatalf("retracted base union a=b leaked into rule proof:\n%s", resp.ProofLean)
		}
		if !strings.Contains(resp.ProofLean, "ax_rule_injective_inj") {
			t.Fatalf("expected surviving injective_inj rule axiom:\n%s", resp.ProofLean)
		}
		verifyEmittedProofStrict(t, "rule_explain", resp.ProofLean)
	})

	t.Run("WeightedCostAndForbiddenOp", func(t *testing.T) {
		req := `{
			"cost_model": "weighted",
			"op_weights": {"const": 1, "cheap": 2, "expensive": 10},
			"forbidden_ops": ["banned"],
			"terms": [
				{"id": "x", "op": "const", "key": "x"},
				{"id": "bx", "op": "banned", "args": ["x"]},
				{"id": "ex", "op": "expensive", "args": ["x"]},
				{"id": "cx", "op": "cheap", "args": ["x"]}
			],
			"unions": [
				{"a": "bx", "b": "ex"},
				{"a": "ex", "b": "cx"}
			],
			"target": "bx"
		}`
		rc, resp, _ := runCLIForTest(t, context.Background(), []byte(req))
		if rc != 0 || !resp.OK {
			t.Fatalf("expected ok=true rc=0, got rc=%d resp=%+v", rc, resp)
		}
		if resp.ExtractedExpr != "(cheap x)" || resp.ExtractedCost != 3 {
			t.Fatalf("expected (cheap x) cost 3, got %q cost %d", resp.ExtractedExpr, resp.ExtractedCost)
		}
		verifyEmittedProofStrict(t, "weighted_forbidden", resp.ProofLean)
	})
}

func TestCLI_DeterminismAcrossRepeatedRuns(t *testing.T) {
	// Diamond + cycle + retraction tests that spanning-forest insertion and JSON serialization
	// are 100% byte-for-byte deterministic across repeated executions on a multi-step proof DAG.
	req := []byte(`{
		"mode": "explain",
		"namespace": "CliDeterm",
		"theorem_name": "diamond_det",
		"terms": [
			{"id": "a", "op": "const", "key": "a", "file": 1},
			{"id": "b", "op": "const", "key": "b", "file": 1},
			{"id": "m1", "op": "const", "key": "m1", "file": 1},
			{"id": "m2", "op": "const", "key": "m2", "file": 1},
			{"id": "c", "op": "const", "key": "c", "file": 1},
			{"id": "fa", "op": "f", "args": ["a"], "file": 1},
			{"id": "fb", "op": "f", "args": ["b"], "file": 1},
			{"id": "pa", "op": "pair", "args": ["fa", "c"], "file": 1},
			{"id": "pb", "op": "pair", "args": ["fb", "c"], "file": 1}
		],
		"unions": [
			{"a": "a", "b": "m1", "file": 2},
			{"a": "m1", "b": "b", "file": 2},
			{"a": "a", "b": "m2", "file": 1},
			{"a": "m2", "b": "b", "file": 1},
			{"a": "m1", "b": "m2", "file": 1}
		],
		"retracts": [2],
		"target_a": "pa",
		"target_b": "pb"
	}`)

	rc0, resp0, raw0 := runCLIForTest(t, context.Background(), req)
	if rc0 != 0 || !resp0.OK {
		t.Fatalf("baseline determinism run failed: rc=%d resp=%+v", rc0, resp0)
	}
	if resp0.ProofNodes < 5 || resp0.AxiomCount < 2 {
		t.Fatalf("expected non-trivial multi-node diamond proof, got nodes=%d axioms=%d", resp0.ProofNodes, resp0.AxiomCount)
	}
	verifyEmittedProofStrict(t, "determinism_baseline", resp0.ProofLean)

	for i := 1; i <= 15; i++ {
		rc, resp, raw := runCLIForTest(t, context.Background(), req)
		if rc != 0 || !resp.OK {
			t.Fatalf("run %d failed: rc=%d resp=%+v", i, rc, resp)
		}
		if !bytes.Equal(raw, raw0) {
			t.Fatalf("run %d JSON output diverged!\nwant: %s\ngot:  %s", i, string(raw0), string(raw))
		}
		if resp.DAGHash != resp0.DAGHash || resp.ProofLean != resp0.ProofLean || resp.TermCount != resp0.TermCount {
			t.Fatalf("run %d fields diverged", i)
		}
	}
}

func TestCLI_RejectsMalformedJSON(t *testing.T) {
	cases := []struct {
		name    string
		payload string
	}{
		{"empty", ""},
		{"whitespace_only", "   \n\t  "},
		{"syntax_error", `{"terms": [bad`},
		{"unknown_field", `{"terms": [{"id": "a"}], "target": "a", "bogus": 123}`},
		{"trailing_garbage", `{"terms": [{"id": "a"}], "target": "a"} {"extra": true}`},
		{"empty_terms", `{"terms": [], "target": "a"}`},
		{"missing_target", `{"terms": [{"id": "a"}]}`},
		{"duplicate_term", `{"terms": [{"id": "a"}, {"id": "a"}], "target": "a"}`},
		{"forward_ref_child", `{"terms": [{"id": "fa", "op": "f", "args": ["a"]}, {"id": "a"}], "target": "fa"}`},
		{"arity_gt_4", `{"terms": [{"id": "a"}, {"id": "big", "op": "g", "args": ["a","a","a","a","a"]}], "target": "big"}`},
		{"bad_mode", `{"mode": "invalid", "terms": [{"id": "a"}], "target": "a"}`},
		{"bad_namespace_injection", `{"namespace": "Evil\nimport Mathlib", "terms": [{"id": "a"}], "target": "a"}`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			rc, resp, _ := runCLIForTest(t, context.Background(), []byte(tc.payload))
			if rc == 0 || resp.OK || resp.Error == "" {
				t.Fatalf("case %s expected rejection (rc!=0, ok=false, non-empty error), got rc=%d resp=%+v", tc.name, rc, resp)
			}
		})
	}
}

type boundedPanicReader struct {
	remaining int
	maxRead   int
	totalRead int
}

func (r *boundedPanicReader) Read(p []byte) (int, error) {
	if r.remaining <= 0 {
		return 0, io.EOF
	}
	n := len(p)
	if n > r.remaining {
		n = r.remaining
	}
	for i := 0; i < n; i++ {
		p[i] = ' '
	}
	r.remaining -= n
	r.totalRead += n
	if r.totalRead > r.maxRead {
		panic("reader consumed beyond bounded limit!")
	}
	return n, nil
}

func TestCLI_RejectsOversizedStdinDoS(t *testing.T) {
	base := `{"terms":[{"id":"a"}],"target":"a"}`

	// 1. Exact 1 MiB (1<<20 bytes) valid JSON padded with spaces MUST be accepted.
	exact := make([]byte, maxStdinBytes)
	copy(exact, base)
	for i := len(base); i < len(exact); i++ {
		exact[i] = ' '
	}
	rcExact, respExact, _ := runCLIForTest(t, context.Background(), exact)
	if rcExact != 0 || !respExact.OK {
		t.Fatalf("exact 1 MiB valid payload should succeed, got rc=%d resp=%+v", rcExact, respExact)
	}

	// 2. 1 MiB + 1 byte MUST be rejected fail-closed.
	overOne := append(append([]byte(nil), exact...), ' ')
	rcOver1, respOver1, _ := runCLIForTest(t, context.Background(), overOne)
	if rcOver1 == 0 || respOver1.OK || !strings.Contains(respOver1.Error, "1 MiB") {
		t.Fatalf("1 MiB + 1 byte payload must fail closed with 1 MiB error, got rc=%d resp=%+v", rcOver1, respOver1)
	}

	// 3. 2 MiB payload MUST be rejected fail-closed.
	over2M := bytes.Repeat([]byte("a"), 2<<20)
	rcOver2M, respOver2M, _ := runCLIForTest(t, context.Background(), over2M)
	if rcOver2M == 0 || respOver2M.OK || !strings.Contains(respOver2M.Error, "1 MiB") {
		t.Fatalf("2 MiB payload must fail closed with 1 MiB error, got rc=%d resp=%+v", rcOver2M, respOver2M)
	}

	// 4. Streaming DoS guard: 16 MiB stream must stop reading immediately after 1 MiB + 1 byte.
	pr := &boundedPanicReader{remaining: 16 << 20, maxRead: maxStdinBytes + 64}
	var out bytes.Buffer
	rcStream := runCLI(context.Background(), pr, &out)
	if rcStream == 0 {
		t.Fatalf("16 MiB streaming DoS must fail closed")
	}
	if pr.totalRead > maxStdinBytes+1 {
		t.Fatalf("read %d bytes from 16 MiB stream, expected <= %d", pr.totalRead, maxStdinBytes+1)
	}
}

func TestCLI_RejectsMaxStepsOverLimit(t *testing.T) {
	// 1. max_steps == 10001 -> rejected.
	rcOver, respOver, _ := runCLIForTest(t, context.Background(), []byte(`{
		"max_steps": 10001,
		"terms": [{"id": "a"}],
		"target": "a"
	}`))
	if rcOver == 0 || respOver.OK || !strings.Contains(respOver.Error, "max_steps") {
		t.Fatalf("max_steps=10001 must be rejected, got rc=%d resp=%+v", rcOver, respOver)
	}

	// 2. max_steps <= 0 -> rejected.
	for _, bad := range []string{`{"max_steps":0,"terms":[{"id":"a"}],"target":"a"}`, `{"max_steps":-1,"terms":[{"id":"a"}],"target":"a"}`} {
		rc, resp, _ := runCLIForTest(t, context.Background(), []byte(bad))
		if rc == 0 || resp.OK || !strings.Contains(resp.Error, "max_steps") {
			t.Fatalf("payload %s must be rejected, got rc=%d resp=%+v", bad, rc, resp)
		}
	}

	// 3. Operation count exceeding explicit max_steps -> rejected.
	rcBudget, respBudget, _ := runCLIForTest(t, context.Background(), []byte(`{
		"max_steps": 2,
		"terms": [{"id": "a"}, {"id": "b"}, {"id": "c"}],
		"target": "a"
	}`))
	if rcBudget == 0 || respBudget.OK || !strings.Contains(respBudget.Error, "max_steps") {
		t.Fatalf("op count > max_steps must be rejected, got rc=%d resp=%+v", rcBudget, respBudget)
	}

	// 4. Exact max_steps == 10000 -> accepted.
	rcExact, respExact, _ := runCLIForTest(t, context.Background(), []byte(`{
		"max_steps": 10000,
		"terms": [{"id": "a"}],
		"target": "a"
	}`))
	if rcExact != 0 || !respExact.OK {
		t.Fatalf("max_steps=10000 exact boundary must succeed, got rc=%d resp=%+v", rcExact, respExact)
	}
}

func TestCLI_TimeoutBoundsAndCancellation(t *testing.T) {
	// timeout_ms > 5000 -> rejected.
	rcOver, respOver, _ := runCLIForTest(t, context.Background(), []byte(`{
		"timeout_ms": 5001,
		"terms": [{"id": "a"}],
		"target": "a"
	}`))
	if rcOver == 0 || respOver.OK || !strings.Contains(respOver.Error, "timeout_ms") {
		t.Fatalf("timeout_ms=5001 must be rejected, got rc=%d resp=%+v", rcOver, respOver)
	}

	// timeout_ms <= 0 -> rejected.
	rcZero, respZero, _ := runCLIForTest(t, context.Background(), []byte(`{
		"timeout_ms": 0,
		"terms": [{"id": "a"}],
		"target": "a"
	}`))
	if rcZero == 0 || respZero.OK || !strings.Contains(respZero.Error, "timeout_ms") {
		t.Fatalf("timeout_ms=0 must be rejected, got rc=%d resp=%+v", rcZero, respZero)
	}

	// Pre-cancelled context -> rejected cleanly.
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	rcCancel, respCancel, _ := runCLIForTest(t, ctx, []byte(`{
		"timeout_ms": 5000,
		"terms": [{"id": "a"}],
		"target": "a"
	}`))
	if rcCancel == 0 || respCancel.OK {
		t.Fatalf("cancelled context must fail closed, got rc=%d resp=%+v", rcCancel, respCancel)
	}
}

func TestCLI_ConcurrentRaceSafety(t *testing.T) {
	const workers = 8
	var wg sync.WaitGroup
	errs := make(chan string, workers)
	payload := []byte(`{
		"namespace": "RaceTest",
		"theorem_name": "race_eq",
		"terms": [
			{"id": "a", "op": "const", "key": "a"},
			{"id": "b", "op": "const", "key": "b"},
			{"id": "fa", "op": "f", "args": ["a"]},
			{"id": "fb", "op": "f", "args": ["b"]}
		],
		"unions": [{"a": "a", "b": "b"}],
		"target": "fa"
	}`)

	for i := 0; i < workers; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var out bytes.Buffer
			rc := runCLI(context.Background(), bytes.NewReader(payload), &out)
			if rc != 0 {
				errs <- "non-zero exit: " + out.String()
				return
			}
			var resp Response
			if err := json.Unmarshal(out.Bytes(), &resp); err != nil || !resp.OK || len(resp.DAGHash) != 64 {
				errs <- "bad response: " + out.String()
			}
		}()
	}
	wg.Wait()
	close(errs)
	for msg := range errs {
		t.Fatalf("concurrent runCLI failure: %s", msg)
	}
}

func TestCLI_CompiledBinarySubprocessE2E(t *testing.T) {
	binPath := filepath.Join(t.TempDir(), "dred-proof-cli-test.exe")
	buildCmd := exec.Command("go", "build", "-trimpath", "-o", binPath, ".")
	buildCmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("CGO_ENABLED=0 go build failed: %v\n%s", err, string(out))
	}

	// 1. Valid subprocess extraction -> exit 0 + live Lean 4.37.0 verification.
	validReq := `{
		"namespace": "SubprocessE2E",
		"theorem_name": "subproc_extract_eq",
		"terms": [
			{"id": "x", "op": "const", "key": "x"},
			{"id": "y", "op": "const", "key": "y"},
			{"id": "gx", "op": "g", "args": ["x"]},
			{"id": "fgx", "op": "f", "args": ["gx"]}
		],
		"unions": [{"a": "gx", "b": "y"}],
		"target": "fgx"
	}`
	cmd := exec.Command(binPath)
	cmd.Stdin = strings.NewReader(validReq)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		t.Fatalf("subprocess valid request failed: %v\nstdout=%s\nstderr=%s", err, stdout.String(), stderr.String())
	}
	var resp Response
	if err := json.Unmarshal(stdout.Bytes(), &resp); err != nil {
		t.Fatalf("invalid subprocess JSON: %v\nraw=%s", err, stdout.String())
	}
	if !resp.OK || !resp.PureInit437 || resp.ExtractedExpr != "(f y)" || len(resp.DAGHash) != 64 {
		t.Fatalf("unexpected subprocess response: %+v", resp)
	}
	verifyEmittedProofStrict(t, "subprocess_e2e", resp.ProofLean)

	// 2. Oversized > 1 MiB subprocess stdin -> non-zero exit + structured JSON error.
	overCmd := exec.Command(binPath)
	overCmd.Stdin = bytes.NewReader(bytes.Repeat([]byte("{"), maxStdinBytes+128))
	var overOut bytes.Buffer
	overCmd.Stdout = &overOut
	if err := overCmd.Run(); err == nil {
		t.Fatalf("subprocess >1 MiB payload unexpectedly exited 0: %s", overOut.String())
	}
	var overResp Response
	if err := json.Unmarshal(overOut.Bytes(), &overResp); err != nil || overResp.OK || !strings.Contains(overResp.Error, "1 MiB") {
		t.Fatalf("unexpected subprocess >1 MiB error response: err=%v raw=%q", err, overOut.String())
	}

	// 3. max_steps > 10000 subprocess -> non-zero exit + structured JSON error.
	stepsCmd := exec.Command(binPath)
	stepsCmd.Stdin = strings.NewReader(`{"max_steps":10001,"terms":[{"id":"a"}],"target":"a"}`)
	var stepsOut bytes.Buffer
	stepsCmd.Stdout = &stepsOut
	if err := stepsCmd.Run(); err == nil {
		t.Fatalf("subprocess max_steps=10001 unexpectedly exited 0: %s", stepsOut.String())
	}
	var stepsResp Response
	if err := json.Unmarshal(stepsOut.Bytes(), &stepsResp); err != nil || stepsResp.OK || !strings.Contains(stepsResp.Error, "max_steps") {
		t.Fatalf("unexpected subprocess max_steps error response: err=%v raw=%q", err, stepsOut.String())
	}

	// 4. Compiled binary `diff-check` and `verify-machcert` batch JSONL subcommands.
	benchCert := egglog.BuildBenchmarkISACert()
	validJSON, err := egglog.EmitCanonicalJSON(benchCert)
	if err != nil {
		t.Fatalf("EmitCanonicalJSON failed: %v", err)
	}
	tampered := benchCert
	tampered.TargetRHS = benchCert.TargetLHS // target mismatch
	tamperedPayload, err := egglog.CanonicalCertPayloadBytes(tampered)
	if err != nil {
		t.Fatalf("CanonicalCertPayloadBytes failed: %v", err)
	}
	batchInput := append(append([]byte(nil), validJSON...), tamperedPayload...)
	batchInput = append(batchInput, '\n')

	for _, subcmd := range []string{"diff-check", "verify-machcert"} {
		mcCmd := exec.Command(binPath, subcmd)
		mcCmd.Stdin = bytes.NewReader(batchInput)
		var mcOut, mcErr bytes.Buffer
		mcCmd.Stdout = &mcOut
		mcCmd.Stderr = &mcErr
		if err := mcCmd.Run(); err != nil {
			t.Fatalf("subprocess %s failed: %v\nstdout=%s\nstderr=%s", subcmd, err, mcOut.String(), mcErr.String())
		}
		lines := strings.Split(strings.TrimSpace(mcOut.String()), "\n")
		if len(lines) != 2 {
			t.Fatalf("subprocess %s expected 2 JSONL lines, got %d: %q", subcmd, len(lines), mcOut.String())
		}
		type batchResp struct {
			OK           bool   `json:"ok"`
			FailCode     string `json:"fail_code"`
			FailCodeID   int    `json:"fail_code_id"`
			PCABL2Digest string `json:"pcab_l2_digest"`
		}
		var r0, r1 batchResp
		if err := json.Unmarshal([]byte(lines[0]), &r0); err != nil {
			t.Fatalf("invalid batch line 0: %v", err)
		}
		if err := json.Unmarshal([]byte(lines[1]), &r1); err != nil {
			t.Fatalf("invalid batch line 1: %v", err)
		}
		if !r0.OK || r0.FailCode != "ok" || r0.FailCodeID != 0 || r0.PCABL2Digest != benchCert.PCABL2Digest {
			t.Fatalf("subprocess %s line 0 mismatch: %+v vs digest %q", subcmd, r0, benchCert.PCABL2Digest)
		}
		if r1.OK || r1.FailCode != "target_mismatch" || r1.FailCodeID != int(egglog.CertErrTargetMismatch) || len(r1.PCABL2Digest) != 64 {
			t.Fatalf("subprocess %s line 1 mismatch: %+v", subcmd, r1)
		}
	}
}

func TestCLI_MachCertModeAndBatchVerifier(t *testing.T) {
	cert := egglog.BuildBenchmarkISACert()
	reqBytes, err := json.Marshal(map[string]any{
		"mode":     "verify-machcert",
		"machcert": cert,
	})
	if err != nil {
		t.Fatalf("marshal failed: %v", err)
	}
	rc, resp, _ := runCLIForTest(t, context.Background(), reqBytes)
	if rc != 0 || !resp.OK || resp.FailCode != "ok" || resp.PCABL2Digest != cert.PCABL2Digest {
		t.Fatalf("single verify-machcert failed: rc=%d resp=%+v", rc, resp)
	}

	// Tampered PCAB Level-2 digest must be rejected fail-closed.
	badDigestCert := cert
	badDigestCert.PCABL2Digest = strings.Repeat("0", 64)
	badReq, _ := json.Marshal(map[string]any{
		"mode":     "verify-machcert",
		"machcert": badDigestCert,
	})
	rcBad, respBad, _ := runCLIForTest(t, context.Background(), badReq)
	if rcBad == 0 || respBad.OK || !strings.Contains(respBad.Error, "pcab_l2_digest") {
		t.Fatalf("expected pcab_l2_digest mismatch rejection, got rc=%d resp=%+v", rcBad, respBad)
	}

	// Batch malformed JSONL line fails closed with non-zero exit code.
	var batchOut bytes.Buffer
	rcMal := runMachCertBatchCLI(strings.NewReader("{bad json\n"), &batchOut)
	if rcMal == 0 || !strings.Contains(batchOut.String(), `"malformed_json"`) {
		t.Fatalf("expected malformed_json rejection, got rc=%d out=%q", rcMal, batchOut.String())
	}
}
