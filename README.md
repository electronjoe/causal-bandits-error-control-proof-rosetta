# Proof Rosetta: *Asymmetric Graph Error Control with Low Complexity in Causal Bandits*

[![Verify Lean claims](https://github.com/electronjoe/causal-bandits-error-control-proof-rosetta/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/electronjoe/causal-bandits-error-control-proof-rosetta/actions/workflows/verify-lean.yml)
[![Publish Proof Rosetta](https://github.com/electronjoe/causal-bandits-error-control-proof-rosetta/actions/workflows/pages.yml/badge.svg)](https://github.com/electronjoe/causal-bandits-error-control-proof-rosetta/actions/workflows/pages.yml)

**Live Proof Rosetta Explorer & Dashboard:** <https://electronjoe.github.io/causal-bandits-error-control-proof-rosetta/>

**Bound Manuscript:** Chen Peng, Di Zhang, and Urbashi Mitra, *Asymmetric Graph Error Control with Low Complexity in Causal Bandits*, [arXiv:2408.11240v2](https://arxiv.org/abs/2408.11240v2) (26 Jun 2025; revised from Aug 2024; IEEE Trans. Signal Processing).

## Verification Manifest Summary (`quick` profile, Paranoid Lean CI)

This repository formalizes and audits all six formal mathematical claims of the bound manuscript in **Lean 4** (`leanprover/lean4:v4.33.1`, Mathlib `0df444a360ea`) using isolated `Statements/`, `Routine/`, separable `Proofs/`, generated `Assembly.lean`, and hash-locked `Challenge.lean` / `Solution.lean` for offline **paranoid** CI verification (`leanchecker --fresh` / `Comparator`). Algorithms 1 and 2 (`alg:CSL`, `alg:CSL-UCB`) are pseudocode procedures without formal sample-complexity theorems in the manuscript.

| Claim | Paper Ref | Lean Status | Correspondence | Notes |
| :--- | :--- | :--- | :--- | :--- |
| `prop:decompose` | Proposition 1 (p. 4) | **Closed** (unconditional) | `match` | Exact incoming-edge DAG partition & uniqueness (`Assembly.prop_decompose`) |
| `prop:I_decomp` | Proposition 2 (p. 5, App. A p. 12) | **Closed** (unconditional) | `difference` (awaits author confirmation) | Proves Appendix A density factorization under repaired **joint** independence $(Z_1, Z_3) \perp (Z_2, Z_4)$ and LinSEM MI splitting; formalizes counterexample to Appendix A's pairwise-independence statement |
| `prop:graph_error` | Proposition 3 (p. 5, App. B p. 13) | **Closed** (unconditional) | `difference` (awaits author confirmation) | Proves both FP-only unbiasedness and FN-only omitted-variable bias; makes Gram invertibility, $\nu_i$ centering, and conditioned-design exogeneity explicit |
| `lem:moment_bound` | Lemma 1 (p. 7, App. C p. 13) | **Closed** (unconditional) | `difference` (awaits author confirmation) | Proves exact $m$-th moment bound via orthogonal diagonalization, Jensen, Gamma-ratio identity, and factorial product bound — repaired to hold for singular PSD DAG covariances without inverting $\bm{\Lambda}_i$ |
| `lem:sv_bound` | Lemma 2 (p. 7, App. D pp. 13–14) | **Conditional** (assumes `TroppSubExpBernstein`) | `difference` (awaits author confirmation) | Proves Hermitian dilation powers $\bm{H}_i^m \preceq \|c_i\|_2^m \bm{I}$, spectral preservation $\lambda_{\max}(\bm{H}(M)) = \sigma_{\max}(M)$, and tail inversion; exposes dropped Gaussian-regime cap (counterexample proved at $N=1, \delta=1/2$) and invalid DAG column-independence claim |
| `thm:conf_bound` | Theorem 1 (p. 7, App. E p. 14) | **Conditional** (assumes `TroppSubExpBernstein`) | `difference` (awaits author confirmation) | Proves deterministic Woodbury/resolvent perturbation bound and reduces to Lemma 2; adds missing invertibility of $\bm{I} - \widehat{\bm{B}}_{\bm{a}}^t$ and $\bm{\mu}_{\bm{a}} \neq \bm{0}$ (avoiding $0 \ge 0$ degeneracy) |

- **Axiom profile:** Standard classical axioms (`Classical.choice`, `Quot.sound`, `propext`) across all audited declarations; zero `sorry` in `Statements/`, `Routine/`, `Proofs/`, `Assembly.lean`, and `Solution.lean`.
- **Deferred `quick`-profile items:** Unattended readings await author confirmation (`comparisons.json`), hypothesis witness search is set to `skip`, and post-closure distillation has not yet been run. Full details are deterministically generated into `dist/VERIFICATION.md`.

## Verified Manuscript Discrepancies & Proposed Edits (`manuscript-edits.json`)

Six verbatim-verified manuscript discrepancies are logged in [`manuscript-edits.json`](manuscript-edits.json):

1. **`edit-lem-sv-bound-regime` (`lem:sv_bound`, Section IV & Appendix D):** Appendix D (eq. 775) invokes Tropp's sub-exponential matrix Bernstein inequality in its Gaussian regime $\xi \le \sqrt{4N / \max_i \lambda_{\max}(\bm{\Phi}_i)} \sum_i \lambda_{\max}(\bm{\Phi}_i)$, then solves for $\xi(\delta)$ and states Lemma 2 unconditionally for all $\delta$. Substituting $\xi(\delta)$ back yields $\ln(2N/\delta) \le \sqrt{\frac{N}{N+2}} \frac{\sum_i \lambda_i}{\max_i \lambda_i}$, which fails for small $\delta$, fails for **all** $\delta \in (0, 1]$ when $N = 1$ (formally proved in `Proofs.LemSvBound.regime_constraint_fails_N_eq_one` at $N=1, \delta=1/2$), and fails whenever a single $\lambda_j$ dominates.
2. **`edit-lem-sv-bound-col-indep` (`lem:sv_bound`, Appendix D line 734):** Appendix D asserts that columns of $\Delta \bm{B}_{\bm{a}}^t$ are learned independently, which fails across ancestor–descendant pairs in a causal DAG because node $i$'s exogenous noise $\epsilon_i$ enters the design matrix $\bm{X}_{\widehat{\mathcal{P}}_j}$ of every descendant $j$ of $i$.
3. **`edit-thm-conf-bound-conditions` (`thm:conf_bound`, Section IV):** Theorem 1 inherits Lemma 2's dropped regime constraint and column-independence flaw, omits the invertibility (acyclicity) assumption on $\bm{I} - \widehat{\bm{B}}_{\bm{a}}^t$ required by Appendix E's resolvent identity, and omits $\bm{\mu}_{\bm{a}} \neq \bm{0}$ (when $\bm{\mu}_{\bm{a}} = \bm{0}$, the non-strict event $\{|[\Delta \bm{\mu}]_N| \ge U\}$ becomes $\{0 \ge 0\}$ of probability $1$).
4. **`edit-prop-I-decomp-joint-indep` (`prop:I_decomp`, Appendix A line 622):** The helper lemma states pairwise independence $Z_1 \perp (Z_2, Z_4)$ and $Z_3 \perp (Z_2, Z_4)$, which is insufficient for $f(z_1, z_2, z_3, z_4) = f(z_1, z_3) f(z_2, z_4)$ and $I(Z_1+Z_2; Z_3+Z_4) \le I(Z_1; Z_3) + I(Z_2; Z_4)$ (counterexample formalized in `Proofs.PropIDecomp.pairwise_indep_counterexample_deterministic`); joint block independence $(Z_1, Z_3) \perp (Z_2, Z_4)$ is needed (and holds in the Proposition 2 application).
5. **`edit-lem-moment-bound-singular-cov` (`lem:moment_bound`, Appendix C lines 690–695):** Appendix C writes $\bm{\Lambda}_i^{-1/2}$ on an $N \times N$ covariance matrix even though $|\widehat{\mathcal{P}}_i(a_i)| < N$ in every DAG makes $\bm{\Phi}_{\bm{a}}^t(i)$ singular. Writing $\bm{Q}_i^\top [\Delta \bm{B}_{\bm{a}}^t]_i = \bm{\Lambda}_i^{1/2} \bm{z}_i$ preserves the conclusion for all PSD covariances of rank $\le N$.
6. **`edit-prop-graph-error-centering` (`prop:graph_error`, Appendix B lines 651–658):** Equations (652)–(653) write uncentered noise $\bm{\epsilon}_i^{1:t}$ (mean $\nu_i$) while eq. (658) substitutes zero-mean $\tilde{\bm{\epsilon}}_i^{1:t}$ without subtracting $\nu_i$ from $\bm{X}_i^{1:t}$; Gram invertibility and exclusion of node $i$ and its descendants from $\widehat{\mathcal{P}}_i(a_i)$ are also made explicit.

## Local Reproduction

```bash
# 1. Fetch precompiled Mathlib .oleans and build all Lean libraries
cd lean
lake exe cache get
lake build Statements Routine Proofs Assembly Challenge Solution

# 2. Verify Challenge/Solution hash lock and run independent kernel check
cd ..
python3 tools/proof-atlas/scripts/atlas.py challenge . --check
cd lean && lake env leanchecker --fresh Solution

# 3. Re-audit all assembled claims and rebuild the static Proof Rosetta + manifest
cd ..
python3 tools/proof-atlas/scripts/atlas.py assemble . --audit
python3 tools/proof-atlas/scripts/atlas.py build .
python3 tools/proof-atlas/scripts/atlas.py manifest .
```

## AI-Use & Model Provenance Disclosure

The Lean 4 formalization, mathematical audit, blind correspondence readings, and Proof Rosetta packaging in this repository were authored with AI assistance using **Gemini 4 Neon (High)** running the `build-proof-atlas` skill workflow. All formal Lean proofs in `lean/` are independently kernel-checked by Lean 4 (`v4.33.1`) and replayed in offline paranoid GitHub Actions CI (`verify-lean.yml`), while plain-English explanations, correspondence analyses, and proposed manuscript edits remain human-reviewable prose awaiting author confirmation.
