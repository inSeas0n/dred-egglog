// Command dred-proof-cli is a pure-Go (CGO_ENABLED=0) bounded JSON stdin/stdout bridge
// exposing DRed-Extract (ExplainExtraction / ExplainDAG) and Pure-Init Lean 4.37.0
// proof emission (EmitLeanProof with PureInit437: true).
package main

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"slices"
	"strconv"
	"strings"
	"time"

	egglog "github.com/inSeas0n/dred-egglog"
)

const (
	maxStdinBytes   = 1 << 20 // 1 MiB hard stdin ceiling
	maxStepsLimit   = 10000   // hard step ceiling
	defaultMaxSteps = 1000
	maxTimeout      = 5 * time.Second
	maxTimeoutMS    = 5000
	maxTermDepthCap = 8
	maxRulesLimit   = 64
	maxRuleAtoms    = 8
	maxRuleActions  = 8
	maxVarIndex     = 15
)

var (
	errStdinTooLarge = errors.New("stdin exceeds 1 MiB limit")
	errEmptyStdin    = errors.New("empty stdin payload")
)

// Request defines the bounded JSON input schema accepted on stdin.
type Request struct {
	Mode           string            `json:"mode,omitempty"`            // "extract" (default) or "explain"
	MaxSteps       *int              `json:"max_steps,omitempty"`       // [1, 10000]; default 1000
	TimeoutMS      *int              `json:"timeout_ms,omitempty"`      // [1, 5000]; default 5000
	MaxTermDepth   uint32            `json:"max_term_depth,omitempty"`  // [0, 8]; default 0 (F0 term-closed)
	PureInit437    *bool             `json:"pure_init_437,omitempty"`   // default true
	Namespace      string            `json:"namespace,omitempty"`       // default "DredEgglogProof"
	TheoremName    string            `json:"theorem_name,omitempty"`    // default "decremental_eq_proof"
	SuppressAxioms bool              `json:"suppress_axioms,omitempty"` // default false
	CostModel      string            `json:"cost_model,omitempty"`      // "ast_size" (default), "ast_depth", "weighted"
	OpWeights      map[string]uint64 `json:"op_weights,omitempty"`      // per-op weights for cost_model="weighted"
	ForbiddenOps   []string          `json:"forbidden_ops,omitempty"`   // ops mapped to InfCost for cost_model="weighted"
	Terms          []TermSpec        `json:"terms"`
	Unions         []UnionSpec       `json:"unions,omitempty"`
	Facts          []FactSpec        `json:"facts,omitempty"`
	Rules          []RuleSpec        `json:"rules,omitempty"`
	Retracts       []uint32          `json:"retracts,omitempty"`
	Target         string             `json:"target,omitempty"`   // target term ID for mode="extract"
	TargetA        string             `json:"target_a,omitempty"` // left target term ID for mode="explain"
	TargetB        string             `json:"target_b,omitempty"` // right target term ID for mode="explain"
	MachCert       *egglog.MachCertV1 `json:"machcert,omitempty"` // certificate payload for mode="verify-machcert"
}

// TermSpec declares one interned constant (arity 0) or composite application (arity 1..4).
type TermSpec struct {
	ID   string   `json:"id"`
	Op   string   `json:"op,omitempty"`
	Key  string   `json:"key,omitempty"`
	Args []string `json:"args,omitempty"`
	File uint32   `json:"file,omitempty"` // default 1
}

// UnionSpec asserts a base equality a = b owned by logical file File (default 1).
type UnionSpec struct {
	A    string `json:"a"`
	B    string `json:"b"`
	File uint32 `json:"file,omitempty"` // default 1
}

// FactSpec asserts a base relational tuple owned by logical file File (default 1).
type FactSpec struct {
	Rel  string   `json:"rel"`
	Args []string `json:"args"`
	Tag  uint32   `json:"tag,omitempty"`
	File uint32   `json:"file,omitempty"` // default 1
}

// BodyAtomSpec defines one Stratum-0 rule body atom ("rel", "term", or "eq").
type BodyAtomSpec struct {
	Kind     string  `json:"kind"`
	Rel      string  `json:"rel,omitempty"`
	Op       string  `json:"op,omitempty"`
	Vars     []uint8 `json:"vars"`
	Tag      uint32  `json:"tag,omitempty"`
	MatchTag bool    `json:"match_tag,omitempty"`
}

// HeadActionSpec defines one Stratum-0 rule head action ("union", "fact", or "skolem").
type HeadActionSpec struct {
	Kind string  `json:"kind"`
	Rel  string  `json:"rel,omitempty"`
	Op   string  `json:"op,omitempty"`
	Vars []uint8 `json:"vars"`
	Tag  uint32  `json:"tag,omitempty"`
}

// RuleSpec defines a declarative Stratum-0 monotone rule.
type RuleSpec struct {
	Name    string           `json:"name"`
	Body    []BodyAtomSpec   `json:"body"`
	Actions []HeadActionSpec `json:"actions"`
}

// Response defines the deterministic JSON output schema written to stdout.
type Response struct {
	OK            bool   `json:"ok"`
	ProofLean     string `json:"proof_lean,omitempty"`
	TermCount     int    `json:"term_count"`
	DAGHash       string `json:"dag_hash,omitempty"`
	PureInit437   bool   `json:"pure_init_437"`
	ExtractedExpr string `json:"extracted_expr,omitempty"`
	ExtractedCost uint64 `json:"extracted_cost,omitempty"`
	ProofNodes    int    `json:"proof_nodes,omitempty"`
	AxiomCount    int    `json:"axiom_count,omitempty"`
	FailCode      string `json:"fail_code,omitempty"`
	PCABL2Digest  string `json:"pcab_l2_digest,omitempty"`
	Error         string `json:"error,omitempty"`
}

func main() {
	if len(os.Args) > 1 {
		switch os.Args[1] {
		case "verify-machcert", "diff-check":
			os.Exit(runMachCertBatchCLI(os.Stdin, os.Stdout))
		}
	}
	os.Exit(runCLI(context.Background(), os.Stdin, os.Stdout))
}

// runMachCertBatchCLI streams newline-delimited MachCertV1 JSON objects on stdin
// and writes one compact JSONL verification record per line to stdout:
// {"ok":bool,"fail_code":string,"fail_code_id":int,"pcab_l2_digest":string}
func runMachCertBatchCLI(in io.Reader, out io.Writer) int {
	br := bufio.NewReaderSize(in, 256*1024)
	bw := bufio.NewWriterSize(out, 256*1024)
	defer bw.Flush()

	hadErr := false
	var lineOut []byte
	for {
		rawLine, readErr := br.ReadBytes('\n')
		if readErr != nil && !errors.Is(readErr, io.EOF) {
			hadErr = true
			break
		}
		trimmed := bytes.TrimSpace(rawLine)
		if len(trimmed) > 0 {
			var cert egglog.MachCertV1
			if err := json.Unmarshal(trimmed, &cert); err != nil {
				hadErr = true
				_, _ = bw.WriteString("{\"ok\":false,\"fail_code\":\"malformed_json\",\"fail_code_id\":255,\"pcab_l2_digest\":\"\"}\n")
			} else {
				ok, code := egglog.VerifyCertStack(cert.Terms, cert.Rules, cert.Steps, cert.TargetLHS, cert.TargetRHS)
				payloadBytes, pErr := egglog.CanonicalCertPayloadBytes(cert)
				digestHex := ""
				if pErr == nil {
					digestHex = egglog.ComputePCABLevel2DigestHex(payloadBytes)
				} else {
					hadErr = true
				}
				lineOut = lineOut[:0]
				lineOut = append(lineOut, `{"ok":`...)
				if ok {
					lineOut = append(lineOut, "true"...)
				} else {
					lineOut = append(lineOut, "false"...)
				}
				lineOut = append(lineOut, `,"fail_code":"`...)
				lineOut = append(lineOut, code.String()...)
				lineOut = append(lineOut, `","fail_code_id":`...)
				lineOut = strconv.AppendUint(lineOut, uint64(code), 10)
				lineOut = append(lineOut, `,"pcab_l2_digest":"`...)
				lineOut = append(lineOut, digestHex...)
				lineOut = append(lineOut, "\"}\n"...)
				if _, wErr := bw.Write(lineOut); wErr != nil {
					hadErr = true
					break
				}
			}
		}
		if errors.Is(readErr, io.EOF) {
			break
		}
	}
	if err := bw.Flush(); err != nil {
		return 1
	}
	if hadErr {
		return 1
	}
	return 0
}

func writeJSON(w io.Writer, resp Response) error {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(resp); err != nil {
		return err
	}
	_, err := w.Write(buf.Bytes())
	return err
}

func readBoundedInput(r io.Reader) ([]byte, error) {
	// Strictly cap buffered stdin at 1 MiB via io.LimitReader, then probe 1 trailing byte
	// to fail closed on oversized payloads without buffering unbounded data.
	data, err := io.ReadAll(io.LimitReader(r, 1<<20))
	if err != nil {
		return nil, fmt.Errorf("read stdin: %w", err)
	}
	n, tailErr := io.CopyN(io.Discard, r, 1)
	if n > 0 {
		return nil, errStdinTooLarge
	}
	if tailErr != nil && !errors.Is(tailErr, io.EOF) {
		return nil, fmt.Errorf("read stdin tail: %w", tailErr)
	}
	if len(bytes.TrimSpace(data)) == 0 {
		return nil, errEmptyStdin
	}
	return data, nil
}

func decodeRequest(data []byte) (Request, error) {
	var req Request
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&req); err != nil {
		return Request{}, fmt.Errorf("malformed JSON request: %w", err)
	}
	var trailing any
	if err := dec.Decode(&trailing); err != io.EOF {
		return Request{}, errors.New("malformed JSON request: trailing tokens after JSON object")
	}
	return req, nil
}

func runCLI(parentCtx context.Context, in io.Reader, out io.Writer) int {
	raw, err := readBoundedInput(in)
	if err != nil {
		_ = writeJSON(out, Response{
			OK:          false,
			PureInit437: true,
			Error:       err.Error(),
		})
		return 1
	}

	req, err := decodeRequest(raw)
	if err != nil {
		_ = writeJSON(out, Response{
			OK:          false,
			PureInit437: true,
			Error:       err.Error(),
		})
		return 1
	}

	pureInit437 := true
	if req.PureInit437 != nil {
		pureInit437 = *req.PureInit437
	}

	timeout := maxTimeout
	if req.TimeoutMS != nil {
		if *req.TimeoutMS <= 0 || *req.TimeoutMS > maxTimeoutMS {
			_ = writeJSON(out, Response{
				OK:          false,
				PureInit437: pureInit437,
				Error:       fmt.Sprintf("timeout_ms %d out of bounds [1, %d]", *req.TimeoutMS, maxTimeoutMS),
			})
			return 1
		}
		timeout = time.Duration(*req.TimeoutMS) * time.Millisecond
	}

	ctx, cancel := context.WithTimeout(parentCtx, timeout)
	defer cancel()

	type execResult struct {
		resp Response
		err  error
	}
	ch := make(chan execResult, 1)
	go func() {
		resp, execErr := executeRequest(ctx, req, pureInit437)
		ch <- execResult{resp: resp, err: execErr}
	}()

	select {
	case <-ctx.Done():
		_ = writeJSON(out, Response{
			OK:          false,
			PureInit437: pureInit437,
			Error:       fmt.Sprintf("execution cancelled or timed out (limit <= %dms): %v", timeout.Milliseconds(), ctx.Err()),
		})
		return 1
	case res := <-ch:
		if res.err != nil {
			_ = writeJSON(out, Response{
				OK:          false,
				PureInit437: pureInit437,
				Error:       res.err.Error(),
			})
			return 1
		}
		if err := writeJSON(out, res.resp); err != nil {
			return 1
		}
		return 0
	}
}

func resolveMode(req Request) (string, error) {
	mode := strings.TrimSpace(req.Mode)
	if mode == "" {
		if req.Target != "" {
			if req.TargetA != "" || req.TargetB != "" {
				return "", errors.New("specify either target (extract) or target_a/target_b (explain), not both")
			}
			return "extract", nil
		}
		if req.TargetA != "" && req.TargetB != "" {
			return "explain", nil
		}
		return "", errors.New("missing target (for extract mode) or target_a/target_b (for explain mode)")
	}
	switch mode {
	case "extract":
		if req.Target == "" {
			return "", errors.New("extract mode requires non-empty target")
		}
		return mode, nil
	case "explain":
		if req.TargetA == "" || req.TargetB == "" {
			return "", errors.New("explain mode requires non-empty target_a and target_b")
		}
		return mode, nil
	case "verify-machcert":
		if req.MachCert == nil {
			return "", errors.New("verify-machcert mode requires non-empty machcert object")
		}
		return mode, nil
	default:
		return "", fmt.Errorf("unsupported mode %q (want \"extract\", \"explain\", or \"verify-machcert\")", mode)
	}
}

func executeRequest(ctx context.Context, req Request, pureInit437 bool) (Response, error) {
	if err := ctx.Err(); err != nil {
		return Response{}, err
	}

	mode, err := resolveMode(req)
	if err != nil {
		return Response{}, err
	}

	if mode == "verify-machcert" {
		mc := *req.MachCert
		ok, code := egglog.VerifyCertStack(mc.Terms, mc.Rules, mc.Steps, mc.TargetLHS, mc.TargetRHS)
		payloadBytes, pErr := egglog.CanonicalCertPayloadBytes(mc)
		if pErr != nil {
			return Response{}, fmt.Errorf("canonical payload encoding failed: %w", pErr)
		}
		digest := egglog.ComputePCABLevel2DigestHex(payloadBytes)
		if mc.PCABL2Digest != "" && mc.PCABL2Digest != digest {
			return Response{}, fmt.Errorf("pcab_l2_digest mismatch: got %q, computed %q", mc.PCABL2Digest, digest)
		}
		if !ok {
			return Response{}, fmt.Errorf("machcert verification failed: %s", code.String())
		}
		return Response{
			OK:           true,
			TermCount:    len(mc.Terms),
			ProofNodes:   len(mc.Steps),
			PureInit437:  pureInit437,
			FailCode:     code.String(),
			PCABL2Digest: digest,
		}, nil
	}

	maxSteps := defaultMaxSteps
	if req.MaxSteps != nil {
		if *req.MaxSteps <= 0 || *req.MaxSteps > maxStepsLimit {
			return Response{}, fmt.Errorf("max_steps %d out of bounds [1, %d]", *req.MaxSteps, maxStepsLimit)
		}
		maxSteps = *req.MaxSteps
	}

	if req.MaxTermDepth > maxTermDepthCap {
		return Response{}, fmt.Errorf("max_term_depth %d exceeds limit %d", req.MaxTermDepth, maxTermDepthCap)
	}
	if len(req.Terms) == 0 {
		return Response{}, errors.New("terms must be non-empty")
	}
	if len(req.Rules) > maxRulesLimit {
		return Response{}, fmt.Errorf("rules count %d exceeds limit %d", len(req.Rules), maxRulesLimit)
	}

	totalOps := len(req.Terms) + len(req.Unions) + len(req.Facts) + len(req.Retracts) + len(req.Rules)
	if totalOps > maxSteps {
		return Response{}, fmt.Errorf("request operation count %d exceeds max_steps %d", totalOps, maxSteps)
	}

	opIDs := make(map[string]egglog.OpID)
	opNames := make(map[egglog.OpID]string)
	internOp := func(name string) (egglog.OpID, error) {
		if name == "" {
			return 0, errors.New("operator name must be non-empty")
		}
		if id, ok := opIDs[name]; ok {
			return id, nil
		}
		if len(opIDs) >= 65534 {
			return 0, errors.New("operator table exhausted")
		}
		id := egglog.OpID(len(opIDs) + 1)
		opIDs[name] = id
		opNames[id] = name
		return id, nil
	}

	relIDs := make(map[string]egglog.RelID)
	internRel := func(name string) (egglog.RelID, error) {
		if name == "" {
			return 0, errors.New("relation name must be non-empty")
		}
		if id, ok := relIDs[name]; ok {
			return id, nil
		}
		if len(relIDs) >= 65534 {
			return 0, errors.New("relation table exhausted")
		}
		id := egglog.RelID(len(relIDs) + 1)
		relIDs[name] = id
		return id, nil
	}

	e := egglog.NewEngine(egglog.Config{
		MaxTermDepth: req.MaxTermDepth,
	})

	// 1. Intern all terms deterministically in input order and record logical file ownership.
	termIDs := make(map[string]egglog.RawID, len(req.Terms))
	fileTerms := make(map[uint32][]egglog.RawID)
	for i, ts := range req.Terms {
		if i&255 == 0 {
			if err := ctx.Err(); err != nil {
				return Response{}, err
			}
		}
		if ts.ID == "" {
			return Response{}, fmt.Errorf("terms[%d]: id must be non-empty", i)
		}
		if _, dup := termIDs[ts.ID]; dup {
			return Response{}, fmt.Errorf("terms[%d]: duplicate term id %q", i, ts.ID)
		}
		if len(ts.Args) > egglog.MaxTermArity {
			return Response{}, fmt.Errorf("terms[%d] (%q): arity %d exceeds max %d", i, ts.ID, len(ts.Args), egglog.MaxTermArity)
		}

		var raw egglog.RawID
		if len(ts.Args) == 0 {
			opName := ts.Op
			if opName == "" {
				opName = "const"
			}
			opID, err := internOp(opName)
			if err != nil {
				return Response{}, fmt.Errorf("terms[%d] (%q): %w", i, ts.ID, err)
			}
			key := ts.Key
			if key == "" {
				key = ts.ID
			}
			raw = e.InternConst(opID, key)
		} else {
			opID, err := internOp(ts.Op)
			if err != nil {
				return Response{}, fmt.Errorf("terms[%d] (%q): %w", i, ts.ID, err)
			}
			children := make([]egglog.RawID, len(ts.Args))
			for j, argID := range ts.Args {
				cid, ok := termIDs[argID]
				if !ok {
					return Response{}, fmt.Errorf("terms[%d] (%q): unknown or forward-referenced child %q", i, ts.ID, argID)
				}
				children[j] = cid
			}
			raw = e.InternApp(opID, children...)
		}

		termIDs[ts.ID] = raw
		fid := ts.File
		if fid == 0 {
			fid = 1
		}
		fileTerms[fid] = append(fileTerms[fid], raw)
	}

	// 2. Register optional declarative Stratum-0 rules in input order.
	for i, rs := range req.Rules {
		if err := ctx.Err(); err != nil {
			return Response{}, err
		}
		if rs.Name == "" {
			return Response{}, fmt.Errorf("rules[%d]: name must be non-empty", i)
		}
		if len(rs.Body) == 0 || len(rs.Body) > maxRuleAtoms {
			return Response{}, fmt.Errorf("rules[%d] (%q): body length %d out of bounds [1, %d]", i, rs.Name, len(rs.Body), maxRuleAtoms)
		}
		if len(rs.Actions) == 0 || len(rs.Actions) > maxRuleActions {
			return Response{}, fmt.Errorf("rules[%d] (%q): actions length %d out of bounds [1, %d]", i, rs.Name, len(rs.Actions), maxRuleActions)
		}
		rule := egglog.Rule{
			Name:    rs.Name,
			Body:    make([]egglog.BodyAtom, len(rs.Body)),
			Actions: make([]egglog.HeadAction, len(rs.Actions)),
		}
		for j, ba := range rs.Body {
			atom, err := parseBodyAtom(ba, internOp, internRel)
			if err != nil {
				return Response{}, fmt.Errorf("rules[%d] (%q) body[%d]: %w", i, rs.Name, j, err)
			}
			rule.Body[j] = atom
		}
		for j, ha := range rs.Actions {
			act, err := parseHeadAction(ha, internOp, internRel)
			if err != nil {
				return Response{}, fmt.Errorf("rules[%d] (%q) actions[%d]: %w", i, rs.Name, j, err)
			}
			rule.Actions[j] = act
		}
		e.AddRule(rule)
	}

	// 3. Apply file terms, unions, and facts using deterministic sequential internal FileIDs
	// so multi-union cycles never suffer Go map-iteration nondeterminism in ApplyFileEdits,
	// while preserving exact atomic logical-file retraction semantics.
	logicalToInternal := make(map[uint32][]egglog.FileID)
	nextInternalFID := egglog.FileID(1)
	allocInternalFID := func(logical uint32) egglog.FileID {
		fid := nextInternalFID
		nextInternalFID++
		logicalToInternal[logical] = append(logicalToInternal[logical], fid)
		return fid
	}

	sortedTermFiles := make([]uint32, 0, len(fileTerms))
	for fid := range fileTerms {
		sortedTermFiles = append(sortedTermFiles, fid)
	}
	slices.Sort(sortedTermFiles)
	for _, logical := range sortedTermFiles {
		if err := ctx.Err(); err != nil {
			return Response{}, err
		}
		ifid := allocInternalFID(logical)
		e.ApplyFileEdits(nil, map[egglog.FileID]egglog.FileSnapshot{
			ifid: {Terms: fileTerms[logical]},
		})
	}

	// Deduplicate unions per logical file and apply one union per ApplyFileEdits call
	// so spanning-forest insertion order is 100% deterministic.
	type fileUnionKey struct {
		file uint32
		a, b egglog.RawID
	}
	seenFileUnion := make(map[fileUnionKey]struct{}, len(req.Unions))
	fileUnionPairs := make(map[uint32][]egglog.UnionPair)
	for i, us := range req.Unions {
		if i&255 == 0 {
			if err := ctx.Err(); err != nil {
				return Response{}, err
			}
		}
		a, okA := termIDs[us.A]
		if !okA {
			return Response{}, fmt.Errorf("unions[%d]: unknown term %q", i, us.A)
		}
		b, okB := termIDs[us.B]
		if !okB {
			return Response{}, fmt.Errorf("unions[%d]: unknown term %q", i, us.B)
		}
		logical := us.File
		if logical == 0 {
			logical = 1
		}
		ca, cb := a, b
		if ca > cb {
			ca, cb = cb, ca
		}
		uk := fileUnionKey{file: logical, a: ca, b: cb}
		if _, dup := seenFileUnion[uk]; dup {
			continue
		}
		seenFileUnion[uk] = struct{}{}
		pair := egglog.UnionPair{A: a, B: b}
		fileUnionPairs[logical] = append(fileUnionPairs[logical], pair)
		ifid := allocInternalFID(logical)
		e.ApplyFileEdits(nil, map[egglog.FileID]egglog.FileSnapshot{
			ifid: {Unions: []egglog.UnionPair{pair}},
		})
		if req.MaxTermDepth > 0 && len(e.LiveTerms()) > maxStepsLimit {
			return Response{}, fmt.Errorf("live term count %d exceeds hard bound %d", len(e.LiveTerms()), maxStepsLimit)
		}
	}

	for i, fs := range req.Facts {
		if i&255 == 0 {
			if err := ctx.Err(); err != nil {
				return Response{}, err
			}
		}
		if len(fs.Args) == 0 || len(fs.Args) > egglog.MaxTermArity {
			return Response{}, fmt.Errorf("facts[%d]: arity %d out of bounds [1, %d]", i, len(fs.Args), egglog.MaxTermArity)
		}
		relID, err := internRel(fs.Rel)
		if err != nil {
			return Response{}, fmt.Errorf("facts[%d]: %w", i, err)
		}
		fk := egglog.FactKey{
			Rel:   relID,
			Arity: uint8(len(fs.Args)),
			Tag:   fs.Tag,
		}
		for j, argID := range fs.Args {
			rid, ok := termIDs[argID]
			if !ok {
				return Response{}, fmt.Errorf("facts[%d]: unknown arg term %q", i, argID)
			}
			fk.Args[j] = rid
		}
		logical := fs.File
		if logical == 0 {
			logical = 1
		}
		ifid := allocInternalFID(logical)
		e.ApplyFileEdits(nil, map[egglog.FileID]egglog.FileSnapshot{
			ifid: {Facts: []egglog.FactKey{fk}},
		})
		if req.MaxTermDepth > 0 && len(e.LiveTerms()) > maxStepsLimit {
			return Response{}, fmt.Errorf("live term count %d exceeds hard bound %d", len(e.LiveTerms()), maxStepsLimit)
		}
	}
	if len(e.LiveTerms()) > maxStepsLimit {
		return Response{}, fmt.Errorf("live term count %d exceeds hard bound %d", len(e.LiveTerms()), maxStepsLimit)
	}

	// 4. Apply any logical-file retractions deterministically and collect excluded axiom audit comments.
	var retractedAxiomComments []string
	if len(req.Retracts) > 0 {
		if err := ctx.Err(); err != nil {
			return Response{}, err
		}
		retractSet := make(map[uint32]struct{}, len(req.Retracts))
		var internalToRetract []egglog.FileID
		var candidateRetracted []egglog.UnionPair
		for _, logical := range req.Retracts {
			if logical == 0 {
				logical = 1
			}
			if _, seen := retractSet[logical]; seen {
				continue
			}
			retractSet[logical] = struct{}{}
			internalToRetract = append(internalToRetract, logicalToInternal[logical]...)
			candidateRetracted = append(candidateRetracted, fileUnionPairs[logical]...)
		}
		if len(internalToRetract) > 0 {
			e.Retract(internalToRetract...)
		}
		surviving := make(map[string]struct{})
		for _, ax := range e.SurvivingBaseAxioms() {
			surviving[ax.AxiomID] = struct{}{}
		}
		seenComment := make(map[string]struct{})
		for _, p := range candidateRetracted {
			ca, cb := p.A, p.B
			if ca > cb {
				ca, cb = cb, ca
			}
			axID := fmt.Sprintf("ax_eq_%d_%d", ca, cb)
			if _, alive := surviving[axID]; !alive {
				if _, dup := seenComment[axID]; !dup {
					seenComment[axID] = struct{}{}
					retractedAxiomComments = append(retractedAxiomComments, axID)
				}
			}
		}
		slices.Sort(retractedAxiomComments)
	}

	if err := ctx.Err(); err != nil {
		return Response{}, err
	}

	// 5. Execute DRed-Extract (ExplainExtraction) or ExplainDAG and validate zero-ghost proof.
	var edag *egglog.ExtractedDAG
	var pdag *egglog.ProofDAG
	switch mode {
	case "extract":
		targetRaw, ok := termIDs[req.Target]
		if !ok {
			return Response{}, fmt.Errorf("unknown target term %q", req.Target)
		}
		costFn, err := buildCostFunc(req, internOp)
		if err != nil {
			return Response{}, err
		}
		ext := egglog.NewExtractor(e, egglog.ExtractorConfig{Cost: costFn})
		defer ext.Close()

		edag, pdag, err = ext.ExplainExtraction(targetRaw)
		if err != nil {
			return Response{}, fmt.Errorf("DRed-Extract failed: %w", err)
		}
		if err := e.ValidateExtractionProof(edag, pdag); err != nil {
			return Response{}, fmt.Errorf("extraction proof validation failed: %w", err)
		}
	case "explain":
		aRaw, okA := termIDs[req.TargetA]
		if !okA {
			return Response{}, fmt.Errorf("unknown target_a term %q", req.TargetA)
		}
		bRaw, okB := termIDs[req.TargetB]
		if !okB {
			return Response{}, fmt.Errorf("unknown target_b term %q", req.TargetB)
		}
		pdag, err = e.ExplainDAG(aRaw, bRaw)
		if err != nil {
			return Response{}, fmt.Errorf("ExplainDAG failed: %w", err)
		}
		if err := e.ValidateProofDAG(pdag); err != nil {
			return Response{}, fmt.Errorf("proof DAG validation failed: %w", err)
		}
	}

	if len(pdag.Nodes) > maxSteps {
		return Response{}, fmt.Errorf("proof DAG node count %d exceeds max_steps %d", len(pdag.Nodes), maxSteps)
	}
	if err := ctx.Err(); err != nil {
		return Response{}, err
	}

	// 6. Emit Lean proof certificate (PureInit437 defaults to true).
	proofLean, err := egglog.EmitLeanProof(pdag, egglog.LeanEmitOptions{
		Namespace:       req.Namespace,
		TheoremName:     req.TheoremName,
		RetractedAxioms: retractedAxiomComments,
		SuppressAxioms:  req.SuppressAxioms,
		PureInit437:     pureInit437,
	})
	if err != nil {
		return Response{}, fmt.Errorf("EmitLeanProof failed: %w", err)
	}

	resp := Response{
		OK:          true,
		ProofLean:   proofLean,
		TermCount:   len(pdag.Terms),
		DAGHash:     computeDAGHash(edag, pdag),
		PureInit437: pureInit437,
		ProofNodes:  len(pdag.Nodes),
		AxiomCount:  len(pdag.UsedAxioms),
	}
	if edag != nil {
		resp.ExtractedExpr = edag.Format(opNames)
		resp.ExtractedCost = edag.TotalCost
	}
	return resp, nil
}

func buildCostFunc(req Request, internOp func(string) (egglog.OpID, error)) (egglog.CostFunc, error) {
	switch req.CostModel {
	case "", "ast_size":
		return egglog.AstSizeCost, nil
	case "ast_depth":
		return egglog.AstDepthCost, nil
	case "weighted":
		weights := make(map[egglog.OpID]uint64, len(req.OpWeights)+len(req.ForbiddenOps))
		weightKeys := make([]string, 0, len(req.OpWeights))
		for k := range req.OpWeights {
			weightKeys = append(weightKeys, k)
		}
		slices.Sort(weightKeys)
		for _, k := range weightKeys {
			id, err := internOp(k)
			if err != nil {
				return nil, fmt.Errorf("op_weights[%q]: %w", k, err)
			}
			weights[id] = req.OpWeights[k]
		}
		forb := slices.Clone(req.ForbiddenOps)
		slices.Sort(forb)
		for _, k := range forb {
			id, err := internOp(k)
			if err != nil {
				return nil, fmt.Errorf("forbidden_ops[%q]: %w", k, err)
			}
			weights[id] = egglog.InfCost
		}
		return egglog.WeightedOpCost(weights, 1), nil
	default:
		return nil, fmt.Errorf("unsupported cost_model %q (want \"ast_size\", \"ast_depth\", or \"weighted\")", req.CostModel)
	}
}

func parseVars(in []uint8, minLen, maxLen int) ([egglog.MaxTermArity + 1]uint8, error) {
	var out [egglog.MaxTermArity + 1]uint8
	if len(in) < minLen || len(in) > maxLen {
		return out, fmt.Errorf("vars length %d out of bounds [%d, %d]", len(in), minLen, maxLen)
	}
	for i, v := range in {
		if v > maxVarIndex {
			return out, fmt.Errorf("vars[%d]=%d exceeds max var index %d", i, v, maxVarIndex)
		}
		out[i] = v
	}
	return out, nil
}

func parseBodyAtom(ba BodyAtomSpec, internOp func(string) (egglog.OpID, error), internRel func(string) (egglog.RelID, error)) (egglog.BodyAtom, error) {
	switch ba.Kind {
	case "rel":
		relID, err := internRel(ba.Rel)
		if err != nil {
			return egglog.BodyAtom{}, err
		}
		vars, err := parseVars(ba.Vars, 1, egglog.MaxTermArity)
		if err != nil {
			return egglog.BodyAtom{}, err
		}
		return egglog.BodyAtom{
			Kind:     egglog.AtomRel,
			Rel:      relID,
			Arity:    uint8(len(ba.Vars)),
			Vars:     vars,
			Tag:      ba.Tag,
			MatchTag: ba.MatchTag,
		}, nil
	case "term":
		opID, err := internOp(ba.Op)
		if err != nil {
			return egglog.BodyAtom{}, err
		}
		vars, err := parseVars(ba.Vars, 1, egglog.MaxTermArity+1)
		if err != nil {
			return egglog.BodyAtom{}, err
		}
		return egglog.BodyAtom{
			Kind:  egglog.AtomTerm,
			Op:    opID,
			Arity: uint8(len(ba.Vars) - 1),
			Vars:  vars,
		}, nil
	case "eq":
		vars, err := parseVars(ba.Vars, 2, 2)
		if err != nil {
			return egglog.BodyAtom{}, err
		}
		return egglog.BodyAtom{
			Kind: egglog.AtomEq,
			Vars: vars,
		}, nil
	default:
		return egglog.BodyAtom{}, fmt.Errorf("unsupported body atom kind %q", ba.Kind)
	}
}

func parseHeadAction(ha HeadActionSpec, internOp func(string) (egglog.OpID, error), internRel func(string) (egglog.RelID, error)) (egglog.HeadAction, error) {
	switch ha.Kind {
	case "union":
		vars, err := parseVars(ha.Vars, 2, 2)
		if err != nil {
			return egglog.HeadAction{}, err
		}
		return egglog.HeadAction{
			Kind: egglog.ActionUnion,
			Vars: vars,
		}, nil
	case "fact":
		relID, err := internRel(ha.Rel)
		if err != nil {
			return egglog.HeadAction{}, err
		}
		vars, err := parseVars(ha.Vars, 1, egglog.MaxTermArity)
		if err != nil {
			return egglog.HeadAction{}, err
		}
		return egglog.HeadAction{
			Kind:  egglog.ActionFact,
			Rel:   relID,
			Arity: uint8(len(ha.Vars)),
			Vars:  vars,
			Tag:   ha.Tag,
		}, nil
	case "skolem":
		opID, err := internOp(ha.Op)
		if err != nil {
			return egglog.HeadAction{}, err
		}
		vars, err := parseVars(ha.Vars, 2, egglog.MaxTermArity+1)
		if err != nil {
			return egglog.HeadAction{}, err
		}
		return egglog.HeadAction{
			Kind:  egglog.ActionSkolem,
			Op:    opID,
			Arity: uint8(len(ha.Vars) - 1),
			Vars:  vars,
		}, nil
	default:
		return egglog.HeadAction{}, fmt.Errorf("unsupported head action kind %q", ha.Kind)
	}
}

// computeDAGHash returns a canonical, map-order-independent SHA-256 hex digest over
// the proof DAG (and extracted DAG when present).
func computeDAGHash(edag *egglog.ExtractedDAG, pdag *egglog.ProofDAG) string {
	h := sha256.New()
	var buf [8]byte
	writeU8 := func(v uint8) {
		buf[0] = v
		_, _ = h.Write(buf[:1])
	}
	writeU16 := func(v uint16) {
		binary.LittleEndian.PutUint16(buf[:2], v)
		_, _ = h.Write(buf[:2])
	}
	writeU32 := func(v uint32) {
		binary.LittleEndian.PutUint32(buf[:4], v)
		_, _ = h.Write(buf[:4])
	}
	writeU64 := func(v uint64) {
		binary.LittleEndian.PutUint64(buf[:8], v)
		_, _ = h.Write(buf[:8])
	}
	writeStr := func(s string) {
		writeU32(uint32(len(s)))
		_, _ = h.Write([]byte(s))
	}

	writeStr("dred-proof-cli-dag-v1")

	if edag != nil {
		writeU8(1)
		writeU32(uint32(edag.RootID))
		writeU64(edag.TotalCost)
		writeU32(uint32(len(edag.Nodes)))
		for _, en := range edag.Nodes {
			writeU32(uint32(en.ID))
			writeU16(uint16(en.Op))
			writeU8(en.Arity)
			writeStr(en.ConstKey)
			for j := uint8(0); j < en.Arity; j++ {
				writeU32(uint32(en.Children[j]))
			}
			writeU64(en.Cost)
			writeU32(uint32(en.SourceRawID))
			writeU32(uint32(en.TermID))
		}
	} else {
		writeU8(0)
	}

	writeU32(uint32(pdag.TargetA))
	writeU32(uint32(pdag.TargetB))
	writeU32(uint32(pdag.RootID))

	termKeys := make([]egglog.RawID, 0, len(pdag.Terms))
	for id := range pdag.Terms {
		termKeys = append(termKeys, id)
	}
	slices.Sort(termKeys)
	writeU32(uint32(len(termKeys)))
	for _, id := range termKeys {
		tk := pdag.Terms[id]
		writeU32(uint32(id))
		writeU16(uint16(tk.Op))
		writeU8(tk.Arity)
		for j := uint8(0); j < tk.Arity; j++ {
			writeU32(uint32(tk.Children[j]))
		}
		writeStr(tk.ConstKey)
	}

	writeU32(uint32(len(pdag.UsedAxioms)))
	for _, ax := range pdag.UsedAxioms {
		writeStr(ax.AxiomID)
		writeStr(ax.Kind)
		writeStr(ax.RuleName)
		writeU32(ax.Rank)
		writeU32(uint32(ax.EndpointA))
		writeU32(uint32(ax.EndpointB))
		writeU32(uint32(len(ax.Premises)))
		for _, prem := range ax.Premises {
			writeU32(uint32(prem.A))
			writeU32(uint32(prem.B))
		}
	}

	writeU32(uint32(len(pdag.Nodes)))
	for _, nd := range pdag.Nodes {
		writeU32(uint32(nd.ID))
		writeU8(uint8(nd.Kind))
		writeU32(uint32(nd.Left))
		writeU32(uint32(nd.Right))
		writeU32(nd.Rank)
		writeStr(nd.AxiomID)
		writeStr(nd.RuleName)
		writeU32(uint32(nd.EndpointA))
		writeU32(uint32(nd.EndpointB))
		if nd.Reversed {
			writeU8(1)
		} else {
			writeU8(0)
		}
		writeU16(uint16(nd.Op))
		writeU8(nd.Arity)
		writeU32(uint32(len(nd.Children)))
		for _, cid := range nd.Children {
			writeU32(uint32(cid))
		}
	}

	return hex.EncodeToString(h.Sum(nil))
}
