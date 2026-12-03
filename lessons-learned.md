# Lessons Learned — Proof Atlas (`causal_bandits_error_control_proof_atlas`)

Continuous skill feedback log recording concrete friction points, tooling observations, Lean audit/correspondence edge cases, and actionable suggestions for improving `build-proof-atlas`.

## 1. Import & Hosting Setup
- **`import_arxiv.py` PDF heading match (`lem:sv_bound`):** `import_arxiv.py` cleanly imported `arXiv:2408.11240v2` (`manuscript/tex/journal.tex`) and matched 5/6 claims to PDF pages automatically, leaving only `lem:sv_bound` unmatched (both Lemma 1 and Lemma 2 appear on page 7, and Lemma 2 also appears in Appendix D on page 14). Reporting candidate page numbers when multiple matches occur would make manual page verification faster.
- **`import_arxiv.py` author name formatting:** arXiv XML returns `"Last, First"` (`"Peng, Chen"`), whereas `SKILL.md` specifies manuscript order (`"Chen Peng"`). Normalizing arXiv author strings in `import_arxiv.py` would avoid a manual edit.
- **`hosting.py` mutually exclusive CLI flags & partial scaffold:** `--github OWNER/REPO --pages` and `--lean-ci --lean-ci-level paranoid` are in a mutually exclusive argparse group, requiring two separate `hosting.py` invocations. Furthermore, `hosting.py --lean-ci` automatically installed `.github/workflows/verify-lean.yml`, but did not install `tools/proof-atlas` or `.github/workflows/pages.yml` (which had to be copied manually from the skill directory). Note also a naming mismatch: the skill reference file is `references/github-pages.yml`, whereas `hosting.py --publish` hardcodes `.github/workflows/pages.yml` (lines 76, 104, 113). Aligning the reference filename with `pages.yml` and auto-installing both workflows + `tools/proof-atlas` would prevent publish errors.

## 2. Lean 4.33.1 & Mathlib Formalization Notes
- **Narrow `Prelude.lean` paid off:** Avoiding wholesale `import Mathlib` kept incremental builds of `Statements/`, `Routine/`, and `Proofs/` fast (~5–10s per edit) after `lake exe cache get` decompressed 8,690 precompiled Mathlib `.olean`s in ~26s.
- **Lean 4.33.1 / Mathlib deprecations encountered:**
  - `Mathlib.Data.Real.Sqrt` → `Mathlib.Analysis.Real.Sqrt`
  - `push_neg` → `push Not`
  - `MeasureTheory.integral_finset_sum` / `integrable_finset_sum` → `integral_finsetSum` / `integrable_finsetSum`
  - `Set.mem_setOf_eq` → `Set.mem_ofPred_eq`
- **`Matrix` lacks an automatic `MeasurableSpace` instance:** `ProbabilityTheory.iIndepFun` on random matrices `Ω → Matrix κ κ ℝ` fails typeclass synthesis unless wrapped via the entrywise product function `fun i ω (rc : κ × κ) => H i ω rc.1 rc.2` (for which `MeasurableSpace.pi` synthesizes automatically).
- **Avoiding `.toReal` default-value flags:** Stating probabilistic tail bounds with `μ { ... } ≤ ENNReal.ofReal δ` instead of `(μ { ... }).toReal ≤ δ` eliminated `.toReal` default-value flags and simplified `MeasureTheory.measure_mono` applications cleanly.
- **Hash-safe paranoid CI ordering worked smoothly:** Pre-configuring `[[lean_lib]] name = "Challenge"` and `[[lean_lib]] name = "Solution"` in `lakefile.toml` BEFORE `atlas.py assemble --audit` kept `lakefile.toml`'s SHA-256 unchanged when running `atlas.py challenge --check`.

## 3. Blind Correspondence & Manuscript Audit Observations
- **Blind Paper Reader caught an appendix page offset:** Our isolated paper reader noticed that Appendix A appears on p. 12 of `paper.pdf` (and Appendices B–C on p. 13, D on pp. 13–14, E on p. 14), catching an initial off-by-one page label in `reader.json`.
- **Blind Lean Reader reported `assumes: none` in `review-inputs --side lean`:** Even though `lem:sv_bound` and `thm:conf_bound` were audited as `conditional` via `atlas.py assemble --audit` with `assumes: ["Statements.MatrixBernstein.TroppSubExpBernstein"]`, the `--side lean` review-inputs JSON did not surface `assumes` prominently enough for the blind Lean reader to see the conditional prerequisite without inspecting `project.json` / `Assembly.lean`. **Actionable skill improvement:** Include the receipt's `assumes` list explicitly at top-level in `atlas.py review-inputs --side lean` so blind Lean readers always report conditional assumptions directly!
- **Formalized counterexamples strengthened the audit:** Proving `Proofs.PropIDecomp.pairwise_indep_counterexample_deterministic` and `Proofs.LemSvBound.regime_constraint_fails_N_eq_one` inside the audited Lean package gave kernel-checked backing to the manuscript edits logged via `atlas.py add-edit`.
