import Prelude
import Statements.MatrixDefs
import Statements.LemSvBound
import Statements.ThmConfBound
import Routine.MatrixAlgebra

open scoped Matrix

namespace Proofs
namespace ThmConfBound

/-- Frobenius upper bound on bilinear forms for unit vectors. -/
private theorem bilinear_bddAbove {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    BddAbove { r : ℝ | ∃ u w : Fin N → ℝ,
      Statements.vecNormSq u = 1 ∧ Statements.vecNormSq w = 1 ∧ r = dotProduct u (M.mulVec w) } := by
  refine ⟨∑ i : Fin N, ∑ j : Fin N, |M i j|, ?_⟩
  rintro r ⟨u, w, hu, hw, rfl⟩
  have hu1 : ∀ i, |u i| ≤ 1 := by
    intro i
    have hle : (u i) ^ 2 ≤ 1 := by
      rw [← hu]
      exact Finset.single_le_sum (f := fun k => (u k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_abs (u i), abs_nonneg (u i)]
  have hw1 : ∀ j, |w j| ≤ 1 := by
    intro j
    have hle : (w j) ^ 2 ≤ 1 := by
      rw [← hw]
      exact Finset.single_le_sum (f := fun k => (w k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_abs (w j), abs_nonneg (w j)]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have habs : u i * (M i j * w j) ≤ |u i| * (|M i j| * |w j|) := by
    rw [← abs_mul, ← abs_mul]; exact le_abs_self _
  have h1 : |u i| * (|M i j| * |w j|) ≤ 1 * (|M i j| * 1) := by
    apply mul_le_mul (hu1 i)
    · exact mul_le_mul_of_nonneg_left (hw1 j) (abs_nonneg _)
    · positivity
    · norm_num
  linarith

/-- Spectral operator-norm bound: `|u ⬝ᵥ M *ᵥ w| ≤ σ_max(M) * ‖u‖₂ * ‖w‖₂`. -/
theorem abs_dot_mulVec_le_sigmaMax {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u w : Fin N → ℝ) :
    |dotProduct u (M.mulVec w)| ≤
      Statements.sigmaMax M * Statements.vecNorm u * Statements.vecNorm w := by
  have hu0 : 0 ≤ Statements.vecNormSq u := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hw0 : 0 ≤ Statements.vecNormSq w := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_cases huz : Statements.vecNormSq u = 0
  · have hzero : ∀ i, u i = 0 := by
      intro i
      have hle : (u i) ^ 2 ≤ 0 := by
        rw [← huz]
        exact Finset.single_le_sum (f := fun k => (u k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    simp [dotProduct, hzero, Statements.vecNorm, huz]
  · by_cases hwz : Statements.vecNormSq w = 0
    · have hzero : ∀ i, w i = 0 := by
        intro i
        have hle : (w i) ^ 2 ≤ 0 := by
          rw [← hwz]
          exact Finset.single_le_sum (f := fun k => (w k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      simp [dotProduct, Matrix.mulVec, hzero, Statements.vecNorm, hwz]
    · have hnu : 0 < Statements.vecNorm u := Real.sqrt_pos.mpr (lt_of_le_of_ne hu0 (Ne.symm huz))
      have hnw : 0 < Statements.vecNorm w := Real.sqrt_pos.mpr (lt_of_le_of_ne hw0 (Ne.symm hwz))
      set uhat : Fin N → ℝ := fun k => u k / Statements.vecNorm u
      set what : Fin N → ℝ := fun k => w k / Statements.vecNorm w
      have hu1 : Statements.vecNormSq uhat = 1 := by
        have hsq : (Statements.vecNorm u) ^ 2 = Statements.vecNormSq u := Real.sq_sqrt hu0
        simp only [Statements.vecNormSq, uhat, div_pow, ← Finset.sum_div]
        change Statements.vecNormSq u / (Statements.vecNorm u) ^ 2 = 1
        rw [hsq]
        exact div_self huz
      have hw1 : Statements.vecNormSq what = 1 := by
        have hsq : (Statements.vecNorm w) ^ 2 = Statements.vecNormSq w := Real.sq_sqrt hw0
        simp only [Statements.vecNormSq, what, div_pow, ← Finset.sum_div]
        change Statements.vecNormSq w / (Statements.vecNorm w) ^ 2 = 1
        rw [hsq]
        exact div_self hwz
      have hscale : dotProduct u (M.mulVec w) =
          Statements.vecNorm u * Statements.vecNorm w * dotProduct uhat (M.mulVec what) := by
        have hu' : u = Statements.vecNorm u • uhat := by
          ext k; simp [uhat, mul_div_cancel₀ _ (ne_of_gt hnu)]
        have hw' : w = Statements.vecNorm w • what := by
          ext k; simp [what, mul_div_cancel₀ _ (ne_of_gt hnw)]
        conv_lhs => rw [hu', hw']
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      have hbdd := bilinear_bddAbove M
      have hpos : dotProduct uhat (M.mulVec what) ≤ Statements.sigmaMax M :=
        le_csSup hbdd ⟨uhat, what, hu1, hw1, rfl⟩
      have hneg : -(dotProduct uhat (M.mulVec what)) ≤ Statements.sigmaMax M := by
        have hne1 : Statements.vecNormSq (-uhat) = 1 := by
          simpa [Statements.vecNormSq] using hu1
        exact le_csSup hbdd ⟨-uhat, what, hne1, hw1, by simp [neg_dotProduct]⟩
      have habs : |dotProduct uhat (M.mulVec what)| ≤ Statements.sigmaMax M :=
        abs_le.mpr ⟨by linarith, hpos⟩
      rw [hscale, abs_mul, abs_of_pos (mul_pos hnu hnw)]
      have hmul := mul_le_mul_of_nonneg_left habs (le_of_lt (mul_pos hnu hnw))
      linarith

/-- Deterministic reward-error perturbation bound (Appendix E, eqs. (800)–(805)):
`|[Δμ_a^t]_N| ≤ ‖[(I - B_hat)⁻¹]_N‖₂ · σ_max(ΔB) · ‖μ_a‖₂`. -/
theorem deterministic_reward_bound {N : ℕ} (B B_hat : Matrix (Fin N) (Fin N) ℝ)
    (ν μ_a μ_hat : Fin N → ℝ) (lastIdx : Fin N)
    (hBhat : IsUnit (1 - B_hat))
    (hTrue : (1 - B)ᵀ.mulVec μ_a = ν)
    (hEst : (1 - B_hat)ᵀ.mulVec μ_hat = ν) :
    |(μ_hat - μ_a) lastIdx| ≤
      Statements.sigmaMax (B_hat - B) *
        Statements.vecNorm (fun r => (1 - B_hat)⁻¹ r lastIdx) *
        Statements.vecNorm μ_a := by
  have hdel := Routine.MatrixAlgebra.delta_mu_identity B B_hat ν μ_a μ_hat hBhat hTrue hEst
  rw [hdel]
  have hdot : (((1 - B_hat)⁻¹)ᵀ.mulVec ((B_hat - B)ᵀ.mulVec μ_a)) lastIdx =
      dotProduct μ_a ((B_hat - B).mulVec (fun r => (1 - B_hat)⁻¹ r lastIdx)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hdot]
  have hle := abs_dot_mulVec_le_sigmaMax (B_hat - B) μ_a (fun r => (1 - B_hat)⁻¹ r lastIdx)
  linarith

/-- Proof of Theorem 1 (`thm:conf_bound`), combining the deterministic Woodbury/resolvent
perturbation bound with Lemma 2 (`Statements.LemSvBound.Statement`). -/
theorem thm_conf_bound (hSv : Statements.LemSvBound.Statement) :
    Statements.ThmConfBound.Statement := by
  intro Ω _ N hN μ _ B B_hat ν μ_a μ_hat lamMax lamMaxAll δ
    _hB hBhat hTrue hEst hMuNe hHyp
  dsimp only
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  have hMuPos : 0 < Statements.vecNorm μ_a := by
    have hex : ∃ r : Fin N, μ_a r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hMuNe (funext hall)
    rcases hex with ⟨r0, hr0⟩
    have hpos : 0 < (μ_a r0) ^ 2 := sq_pos_of_ne_zero hr0
    have hle : (μ_a r0) ^ 2 ≤ Statements.vecNormSq μ_a :=
      Finset.single_le_sum (f := fun r => (μ_a r) ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ r0)
    exact Real.sqrt_pos.mpr (by linarith)
  have hSub :
      { ω | Statements.rewardRadius (fun r => (1 - B_hat ω)⁻¹ r lastIdx) μ_a δ (∑ i : Fin N, lamMax i) ≤
          |(μ_hat ω - μ_a) lastIdx| } ⊆
      { ω | Statements.svRadius N δ (∑ i : Fin N, lamMax i) ≤ Statements.sigmaMax (B_hat ω - B) } := by
    intro ω hω
    have hDet := deterministic_reward_bound B (B_hat ω) ν μ_a (μ_hat ω) lastIdx
      (hBhat ω) hTrue (hEst ω)
    have hColPos : 0 < Statements.vecNorm (fun r => (1 - B_hat ω)⁻¹ r lastIdx) :=
      Real.sqrt_pos.mpr (Routine.MatrixAlgebra.inv_col_normSq_pos (1 - B_hat ω) (hBhat ω) lastIdx)
    have hProdPos : 0 < Statements.vecNorm (fun r => (1 - B_hat ω)⁻¹ r lastIdx) * Statements.vecNorm μ_a :=
      mul_pos hColPos hMuPos
    have hle : Statements.svRadius N δ (∑ i : Fin N, lamMax i) *
          (Statements.vecNorm (fun r => (1 - B_hat ω)⁻¹ r lastIdx) * Statements.vecNorm μ_a) ≤
        Statements.sigmaMax (B_hat ω - B) *
          (Statements.vecNorm (fun r => (1 - B_hat ω)⁻¹ r lastIdx) * Statements.vecNorm μ_a) := by
      simp only [Set.mem_ofPred_eq, Statements.rewardRadius] at hω
      linarith
    exact le_of_mul_le_mul_right hle hProdPos
  exact le_trans (MeasureTheory.measure_mono hSub)
    (hSv N μ (fun ω => B_hat ω - B) lamMax lamMaxAll δ hHyp)

end ThmConfBound
end Proofs
