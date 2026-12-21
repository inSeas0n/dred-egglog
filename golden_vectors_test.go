package egglog

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
)

type gvTermDecl struct {
	ID       int    `json:"id"`
	Op       uint16 `json:"op"`
	ConstKey string `json:"const_key"`
	Args     []int  `json:"args"`
	File     uint32 `json:"file"`
}

type gvUnionDecl struct {
	A    int    `json:"a"`
	B    int    `json:"b"`
	File uint32 `json:"file"`
}

type gvWeightDecl struct {
	Op        uint16 `json:"op"`
	Weight    uint64 `json:"weight"`
	Forbidden bool   `json:"forbidden"`
}

type gvDredCCCase struct {
	Name                string        `json:"name"`
	Terms               []gvTermDecl  `json:"terms"`
	Unions              []gvUnionDecl `json:"unions"`
	RetractFiles        []uint32      `json:"retract_files"`
	QueryA              int           `json:"query_a"`
	QueryB              int           `json:"query_b"`
	ConnectedBefore     bool          `json:"connected_before"`
	ConnectedAfter      bool          `json:"connected_after"`
	MinBaseHopsAfter    int           `json:"min_base_hops_after"`
	SurvivingBaseUnions int           `json:"surviving_base_unions"`
	ProofAllActive      bool          `json:"proof_all_active"`
}

type gvExtractCase struct {
	Name              string         `json:"name"`
	CostModel         string         `json:"cost_model"`
	OpWeights         []gvWeightDecl `json:"op_weights"`
	Terms             []gvTermDecl   `json:"terms"`
	Unions            []gvUnionDecl  `json:"unions"`
	RetractFiles      []uint32       `json:"retract_files"`
	Target            int            `json:"target"`
	ExtractableBefore bool           `json:"extractable_before"`
	CostBefore        uint64         `json:"cost_before"`
	ExtractableAfter  bool           `json:"extractable_after"`
	CostAfter         uint64         `json:"cost_after"`
	UsesSynthetic     bool           `json:"uses_synthetic"`
}

type gvProofCLICase struct {
	Name               string         `json:"name"`
	Mode               string         `json:"mode"`
	CostModel          string         `json:"cost_model"`
	OpWeights          []gvWeightDecl `json:"op_weights"`
	Terms              []gvTermDecl   `json:"terms"`
	Unions             []gvUnionDecl  `json:"unions"`
	RetractFiles       []uint32       `json:"retract_files"`
	Target             int            `json:"target"`
	TargetA            int            `json:"target_a"`
	TargetB            int            `json:"target_b"`
	ExpectedOK         bool           `json:"expected_ok"`
	ExpectedCost       uint64         `json:"expected_cost"`
	ExpectedAxiomCount int            `json:"expected_axiom_count"`
	PureInit437        bool           `json:"pure_init_437"`
}

type gvTmsFact struct {
	FactID string `json:"fact_id"`
	Rel    string `json:"rel"`
	A      string `json:"a"`
	B      string `json:"b"`
}

type gvTmsCase struct {
	Name               string      `json:"name"`
	Facts              []gvTmsFact `json:"facts"`
	RetractIDs         []string    `json:"retract_ids"`
	OpenConjectures    []string    `json:"open_conjectures"`
	SettledConjectures []string    `json:"settled_conjectures"`
	UnbeatenRecords    []string    `json:"unbeaten_records"`
	BeatenRecords      []string    `json:"beaten_records"`
	AdvisoryReviews    []string    `json:"advisory_reviews"`
	OpenCount          int         `json:"open_count"`
	SettledCount       int         `json:"settled_count"`
	UnbeatenCount      int         `json:"unbeaten_count"`
	BeatenCount        int         `json:"beaten_count"`
}

type gvPayload struct {
	Schema           string           `json:"schema"`
	LeanToolchain    string           `json:"lean_toolchain"`
	TotalVectors     int              `json:"total_vectors"`
	DredCCCases      []gvDredCCCase   `json:"dred_cc_cases"`
	DredExtractCases []gvExtractCase  `json:"dred_extract_cases"`
	ProofCLICases    []gvProofCLICase `json:"proof_cli_cases"`
	DredTMSCases     []gvTmsCase      `json:"dred_tms_cases"`
}

func pearsonCorrelation(xs, ys []float64) float64 {
	if len(xs) != len(ys) || len(xs) < 2 {
		return math.NaN()
	}
	var meanX, meanY float64
	for i := range xs {
		meanX += xs[i]
		meanY += ys[i]
	}
	n := float64(len(xs))
	meanX /= n
	meanY /= n
	var num, denX, denY float64
	for i := range xs {
		dx := xs[i] - meanX
		dy := ys[i] - meanY
		num += dx * dy
		denX += dx * dx
		denY += dy * dy
	}
	if denX == 0 || denY == 0 {
		return math.NaN()
	}
	return num / math.Sqrt(denX*denY)
}

func boolFloat(b bool) float64 {
	if b {
		return 1.0
	}
	return 0.0
}

func buildEngineFromDecls(terms []gvTermDecl, unions []gvUnionDecl) (*Engine, map[int]RawID) {
	e := NewEngine(Config{})
	ids := make(map[int]RawID, len(terms))
	fileSnaps := make(map[FileID]FileSnapshot)

	for _, td := range terms {
		var raw RawID
		if len(td.Args) == 0 {
			raw = e.InternConst(OpID(td.Op), td.ConstKey)
		} else {
			children := make([]RawID, len(td.Args))
			for i, argIdx := range td.Args {
				children[i] = ids[argIdx]
			}
			raw = e.InternApp(OpID(td.Op), children...)
		}
		ids[td.ID] = raw
		fid := FileID(td.File)
		snap := fileSnaps[fid]
		snap.Terms = append(snap.Terms, raw)
		fileSnaps[fid] = snap
	}
	for _, ud := range unions {
		fid := FileID(ud.File)
		snap := fileSnaps[fid]
		snap.Unions = append(snap.Unions, UnionPair{A: ids[ud.A], B: ids[ud.B]})
		fileSnaps[fid] = snap
	}
	e.ApplyFileEdits(nil, fileSnaps)
	return e, ids
}

func makeCostFunc(model string, weights []gvWeightDecl) CostFunc {
	switch model {
	case "ast_depth":
		return AstDepthCost
	case "weighted":
		wmap := make(map[OpID]uint64, len(weights))
		for _, wd := range weights {
			if wd.Forbidden {
				wmap[OpID(wd.Op)] = InfCost
			} else {
				wmap[OpID(wd.Op)] = wd.Weight
			}
		}
		return WeightedOpCost(wmap, 1)
	default:
		return AstSizeCost
	}
}

func buildTempBinary(t *testing.T, pkg string) string {
	t.Helper()
	name := filepath.Base(pkg)
	if runtime.GOOS == "windows" {
		name += ".exe"
	}
	outPath := filepath.Join(t.TempDir(), name)
	cmd := exec.Command("go", "build", "-o", outPath, pkg)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("go build %s failed: %v\n%s", pkg, err, string(out))
	}
	return outPath
}

func TestGoldenVectorsDifferentialParity(t *testing.T) {
	raw, err := os.ReadFile(filepath.Join("artifacts", "golden_vectors.json"))
	if err != nil {
		t.Fatalf("read artifacts/golden_vectors.json: %v", err)
	}
	var gv gvPayload
	if err := json.Unmarshal(raw, &gv); err != nil {
		t.Fatalf("unmarshal golden_vectors.json: %v", err)
	}
	if gv.LeanToolchain != "leanprover/lean4:v4.37.0" {
		t.Fatalf("expected leanprover/lean4:v4.37.0, got %q", gv.LeanToolchain)
	}
	totalLoaded := len(gv.DredCCCases) + len(gv.DredExtractCases) + len(gv.ProofCLICases) + len(gv.DredTMSCases)
	if totalLoaded < 16 || totalLoaded != gv.TotalVectors {
		t.Fatalf("expected >= 16 vectors matching total_vectors (%d), got %d", gv.TotalVectors, totalLoaded)
	}

	var leanScores, goScores []float64
	record := func(leanVal, goVal float64) {
		leanScores = append(leanScores, leanVal)
		goScores = append(goScores, goVal)
	}

	// 1. DRed-CC Differential Parity (5 vectors)
	t.Run("DRedCC", func(t *testing.T) {
		for _, tc := range gv.DredCCCases {
			t.Run(tc.Name, func(t *testing.T) {
				e, ids := buildEngineFromDecls(tc.Terms, tc.Unions)
				qa, qb := ids[tc.QueryA], ids[tc.QueryB]

				connBefore := e.Connected(qa, qb)
				record(boolFloat(tc.ConnectedBefore), boolFloat(connBefore))
				if connBefore != tc.ConnectedBefore {
					t.Fatalf("connected_before mismatch: lean=%v go=%v", tc.ConnectedBefore, connBefore)
				}

				for _, fid := range tc.RetractFiles {
					e.Retract(FileID(fid))
				}
				if err := e.CheckInvariants(); err != nil {
					t.Fatalf("CheckInvariants failed after retract: %v", err)
				}

				connAfter := e.Connected(qa, qb)
				record(boolFloat(tc.ConnectedAfter), boolFloat(connAfter))
				if connAfter != tc.ConnectedAfter {
					t.Fatalf("connected_after mismatch: lean=%v go=%v", tc.ConnectedAfter, connAfter)
				}

				var goHops int
				var goProofActive bool
				if connAfter {
					dag, err := e.ExplainDAG(qa, qb)
					if err != nil {
						t.Fatalf("ExplainDAG failed on connected pair: %v", err)
					}
					if err := e.ValidateProofDAG(dag); err != nil {
						t.Fatalf("ValidateProofDAG failed: %v", err)
					}
					goHops = len(dag.UsedAxioms)
					goProofActive = true

					leanSrc, err := EmitLeanProof(dag, LeanEmitOptions{
						Namespace:   "GoldenCC",
						TheoremName: "golden_cc_eq",
						PureInit437: true,
					})
					if err != nil {
						t.Fatalf("EmitLeanProof failed: %v", err)
					}
					requireStrictPureInit437(t, "golden_cc/"+tc.Name, leanSrc)
				} else {
					if _, err := e.ExplainDAG(qa, qb); !errors.Is(err, ErrDisconnected) {
						t.Fatalf("expected ErrDisconnected, got %v", err)
					}
				}
				record(float64(tc.MinBaseHopsAfter), float64(goHops))
				if goHops != tc.MinBaseHopsAfter {
					t.Fatalf("min_base_hops_after mismatch: lean=%d go=%d", tc.MinBaseHopsAfter, goHops)
				}
				record(boolFloat(tc.ProofAllActive), boolFloat(goProofActive))
				if goProofActive != tc.ProofAllActive {
					t.Fatalf("proof_all_active mismatch: lean=%v go=%v", tc.ProofAllActive, goProofActive)
				}

				// Verify RebuildFromBase agrees with incremental DRed-CC.
				e.RebuildFromBase()
				if e.Connected(qa, qb) != connAfter {
					t.Fatalf("RebuildFromBase diverged from incremental DRed-CC")
				}
			})
		}
	})

	// 2. DRed-Extract Differential Parity (5 vectors)
	t.Run("DRedExtract", func(t *testing.T) {
		for _, tc := range gv.DredExtractCases {
			t.Run(tc.Name, func(t *testing.T) {
				e, ids := buildEngineFromDecls(tc.Terms, tc.Unions)
				ext := NewExtractor(e, ExtractorConfig{
					Cost: makeCostFunc(tc.CostModel, tc.OpWeights),
				})
				defer ext.Close()

				target := ids[tc.Target]
				edagBefore, errBefore := ext.Extract(target)
				goExtBefore := errBefore == nil
				var goCostBefore uint64
				if goExtBefore {
					goCostBefore = edagBefore.TotalCost
				}
				record(boolFloat(tc.ExtractableBefore), boolFloat(goExtBefore))
				record(float64(tc.CostBefore), float64(goCostBefore))
				if goExtBefore != tc.ExtractableBefore || goCostBefore != tc.CostBefore {
					t.Fatalf("before retract mismatch: lean=(%v,%d) go=(%v,%d,err=%v)",
						tc.ExtractableBefore, tc.CostBefore, goExtBefore, goCostBefore, errBefore)
				}

				for _, fid := range tc.RetractFiles {
					e.Retract(FileID(fid))
				}

				edagAfter, proofAfter, errAfter := ext.ExplainExtraction(target)
				goExtAfter := errAfter == nil
				var goCostAfter uint64
				goUsesSynth := false
				if goExtAfter {
					goCostAfter = edagAfter.TotalCost
					if err := e.ValidateExtractionProof(edagAfter, proofAfter); err != nil {
						t.Fatalf("ValidateExtractionProof failed: %v", err)
					}
					for _, n := range edagAfter.Nodes {
						if IsSyntheticRaw(n.TermID) {
							goUsesSynth = true
							break
						}
					}
					leanSrc, err := EmitLeanProof(proofAfter, LeanEmitOptions{
						Namespace:   "GoldenExtract",
						TheoremName: "golden_extract_eq",
						PureInit437: true,
					})
					if err != nil {
						t.Fatalf("EmitLeanProof(extract) failed: %v", err)
					}
					requireStrictPureInit437(t, "golden_extract/"+tc.Name, leanSrc)
				} else if !errors.Is(errAfter, ErrUnextractable) {
					t.Fatalf("expected ErrUnextractable, got %v", errAfter)
				}

				record(boolFloat(tc.ExtractableAfter), boolFloat(goExtAfter))
				record(float64(tc.CostAfter), float64(goCostAfter))
				if goExtAfter != tc.ExtractableAfter || goCostAfter != tc.CostAfter {
					t.Fatalf("after retract mismatch: lean=(%v,%d) go=(%v,%d,err=%v)",
						tc.ExtractableAfter, tc.CostAfter, goExtAfter, goCostAfter, errAfter)
				}
				if goUsesSynth != tc.UsesSynthetic {
					t.Fatalf("uses_synthetic mismatch: lean=%v go=%v", tc.UsesSynthetic, goUsesSynth)
				}
			})
		}
	})

	// 3. cmd/dred-proof-cli PureInit437 Differential Parity (4 vectors)
	t.Run("ProofCLI", func(t *testing.T) {
		cliBin := buildTempBinary(t, "./cmd/dred-proof-cli")
		type cliTerm struct {
			ID   string   `json:"id"`
			Op   string   `json:"op,omitempty"`
			Key  string   `json:"key,omitempty"`
			Args []string `json:"args,omitempty"`
			File uint32   `json:"file,omitempty"`
		}
		type cliUnion struct {
			A    string `json:"a"`
			B    string `json:"b"`
			File uint32 `json:"file,omitempty"`
		}
		type cliReq struct {
			Mode         string            `json:"mode"`
			PureInit437  bool              `json:"pure_init_437"`
			CostModel    string            `json:"cost_model,omitempty"`
			OpWeights    map[string]uint64 `json:"op_weights,omitempty"`
			ForbiddenOps []string          `json:"forbidden_ops,omitempty"`
			Terms        []cliTerm         `json:"terms"`
			Unions       []cliUnion        `json:"unions,omitempty"`
			Retracts     []uint32          `json:"retracts,omitempty"`
			Target       string            `json:"target,omitempty"`
			TargetA      string            `json:"target_a,omitempty"`
			TargetB      string            `json:"target_b,omitempty"`
		}
		type cliResp struct {
			OK            bool   `json:"ok"`
			ProofLean     string `json:"proof_lean"`
			PureInit437   bool   `json:"pure_init_437"`
			ExtractedCost uint64 `json:"extracted_cost"`
			AxiomCount    int    `json:"axiom_count"`
			Error         string `json:"error"`
		}

		for _, tc := range gv.ProofCLICases {
			t.Run(tc.Name, func(t *testing.T) {
				idStr := func(id int) string { return fmt.Sprintf("n%d", id) }
				opStr := func(op uint16) string { return fmt.Sprintf("op_%d", op) }
				req := cliReq{
					Mode:        tc.Mode,
					PureInit437: true,
					CostModel:   tc.CostModel,
					Retracts:    tc.RetractFiles,
				}
				if len(tc.OpWeights) > 0 {
					req.OpWeights = make(map[string]uint64)
					for _, wd := range tc.OpWeights {
						if wd.Forbidden {
							req.ForbiddenOps = append(req.ForbiddenOps, opStr(wd.Op))
						} else {
							req.OpWeights[opStr(wd.Op)] = wd.Weight
						}
					}
				}
				for _, td := range tc.Terms {
					args := make([]string, len(td.Args))
					for i, a := range td.Args {
						args[i] = idStr(a)
					}
					req.Terms = append(req.Terms, cliTerm{
						ID:   idStr(td.ID),
						Op:   opStr(td.Op),
						Key:  td.ConstKey,
						Args: args,
						File: td.File,
					})
				}
				for _, ud := range tc.Unions {
					req.Unions = append(req.Unions, cliUnion{
						A:    idStr(ud.A),
						B:    idStr(ud.B),
						File: ud.File,
					})
				}
				if tc.Mode == "extract" {
					req.Target = idStr(tc.Target)
				} else {
					req.TargetA = idStr(tc.TargetA)
					req.TargetB = idStr(tc.TargetB)
				}

				reqBytes, err := json.Marshal(req)
				if err != nil {
					t.Fatalf("marshal cli req: %v", err)
				}
				cmd := exec.Command(cliBin)
				cmd.Stdin = bytes.NewReader(reqBytes)
				outBytes, err := cmd.CombinedOutput()
				if err != nil {
					t.Fatalf("dred-proof-cli exited non-zero: %v\nstdout/stderr: %s", err, string(outBytes))
				}
				var resp cliResp
				if err := json.Unmarshal(outBytes, &resp); err != nil {
					t.Fatalf("unmarshal cli resp: %v\nraw: %s", err, string(outBytes))
				}
				record(boolFloat(tc.ExpectedOK), boolFloat(resp.OK))
				record(float64(tc.ExpectedCost), float64(resp.ExtractedCost))
				record(float64(tc.ExpectedAxiomCount), float64(resp.AxiomCount))
				if resp.OK != tc.ExpectedOK || !resp.PureInit437 {
					t.Fatalf("unexpected CLI response: ok=%v pure437=%v err=%q", resp.OK, resp.PureInit437, resp.Error)
				}
				if resp.ExtractedCost != tc.ExpectedCost {
					t.Fatalf("extracted_cost mismatch: lean=%d go=%d", tc.ExpectedCost, resp.ExtractedCost)
				}
				if resp.AxiomCount != tc.ExpectedAxiomCount {
					t.Fatalf("axiom_count mismatch: lean=%d go=%d", tc.ExpectedAxiomCount, resp.AxiomCount)
				}
				requireStrictPureInit437(t, "golden_cli/"+tc.Name, resp.ProofLean)
			})
		}
	})

	// 4. cmd/dred-tms T7 Stratified Negation & RebuildFromBase Differential Parity (6 vectors)
	t.Run("DRedTMS", func(t *testing.T) {
		tmsBin := buildTempBinary(t, "./cmd/dred-tms")
		type tmsEvalResp struct {
			OK                 bool     `json:"ok"`
			InvariantsOK       bool     `json:"invariants_ok"`
			OpenConjectures    []string `json:"open_conjectures"`
			SettledConjectures []string `json:"settled_conjectures"`
			UnbeatenRecords    []string `json:"unbeaten_records"`
			BeatenRecords      []string `json:"beaten_records"`
			AdvisoryReviews    []string `json:"advisory_reviews"`
		}
		type tmsDiffResp struct {
			OK           bool   `json:"ok"`
			InvariantsOK bool   `json:"invariants_ok"`
			Error        string `json:"error"`
		}

		for _, tc := range gv.DredTMSCases {
			t.Run(tc.Name, func(t *testing.T) {
				var buf bytes.Buffer
				for _, f := range tc.Facts {
					b, err := json.Marshal(f)
					if err != nil {
						t.Fatalf("marshal tms fact: %v", err)
					}
					buf.Write(b)
					buf.WriteByte('\n')
				}
				jsonlPath := filepath.Join(t.TempDir(), tc.Name+".jsonl")
				if err := os.WriteFile(jsonlPath, buf.Bytes(), 0o600); err != nil {
					t.Fatalf("write jsonl: %v", err)
				}

				evalArgs := []string{"eval", "--input", jsonlPath}
				diffArgs := []string{"verify-diff", "--input", jsonlPath}
				if len(tc.RetractIDs) > 0 {
					csv := strings.Join(tc.RetractIDs, ",")
					evalArgs = append(evalArgs, "--retract", csv)
					diffArgs = append(diffArgs, "--retract", csv)
				}

				outEval, err := exec.Command(tmsBin, evalArgs...).CombinedOutput()
				if err != nil {
					t.Fatalf("dred-tms eval failed: %v\n%s", err, string(outEval))
				}
				var evalResp tmsEvalResp
				if err := json.Unmarshal(outEval, &evalResp); err != nil {
					t.Fatalf("unmarshal dred-tms eval: %v\n%s", err, string(outEval))
				}
				if !evalResp.OK || !evalResp.InvariantsOK {
					t.Fatalf("dred-tms eval reported not ok/invariants: %+v", evalResp)
				}

				record(float64(tc.OpenCount), float64(len(evalResp.OpenConjectures)))
				record(float64(tc.SettledCount), float64(len(evalResp.SettledConjectures)))
				record(float64(tc.UnbeatenCount), float64(len(evalResp.UnbeatenRecords)))
				record(float64(tc.BeatenCount), float64(len(evalResp.BeatenRecords)))

				if !slices.Equal(evalResp.OpenConjectures, tc.OpenConjectures) {
					t.Fatalf("open_conjectures mismatch: lean=%v go=%v", tc.OpenConjectures, evalResp.OpenConjectures)
				}
				if !slices.Equal(evalResp.SettledConjectures, tc.SettledConjectures) {
					t.Fatalf("settled_conjectures mismatch: lean=%v go=%v", tc.SettledConjectures, evalResp.SettledConjectures)
				}
				if !slices.Equal(evalResp.UnbeatenRecords, tc.UnbeatenRecords) {
					t.Fatalf("unbeaten_records mismatch: lean=%v go=%v", tc.UnbeatenRecords, evalResp.UnbeatenRecords)
				}
				if !slices.Equal(evalResp.BeatenRecords, tc.BeatenRecords) {
					t.Fatalf("beaten_records mismatch: lean=%v go=%v", tc.BeatenRecords, evalResp.BeatenRecords)
				}
				if !slices.Equal(evalResp.AdvisoryReviews, tc.AdvisoryReviews) {
					t.Fatalf("advisory_reviews mismatch: lean=%v go=%v", tc.AdvisoryReviews, evalResp.AdvisoryReviews)
				}

				// Run verify-diff (incremental DRed-CC vs RebuildFromBase exactness check, Theorem T7d).
				outDiff, err := exec.Command(tmsBin, diffArgs...).CombinedOutput()
				if err != nil {
					t.Fatalf("dred-tms verify-diff failed: %v\n%s", err, string(outDiff))
				}
				var diffResp tmsDiffResp
				if err := json.Unmarshal(outDiff, &diffResp); err != nil {
					t.Fatalf("unmarshal dred-tms verify-diff: %v\n%s", err, string(outDiff))
				}
				if !diffResp.OK || !diffResp.InvariantsOK {
					t.Fatalf("dred-tms verify-diff parity failed: %+v", diffResp)
				}
			})
		}
	})

	// Semantic-Fidelity Guard (arXiv:2610.08144): enforce r >= 0.85 across all paired Lean/Go observables.
	r := pearsonCorrelation(leanScores, goScores)
	if math.IsNaN(r) || r < 0.85 {
		t.Fatalf("semantic-fidelity correlation guard failed: r=%v (n=%d, require >= 0.85)", r, len(leanScores))
	}
	t.Logf("Golden-vector parity verified: %d/20 vectors bit-exact, n=%d paired observables, Pearson r=%.6f (>= 0.85)",
		totalLoaded, len(leanScores), r)
}
