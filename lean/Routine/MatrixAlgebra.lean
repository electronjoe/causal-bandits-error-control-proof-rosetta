import Prelude

open scoped Matrix

namespace Routine
namespace MatrixAlgebra

/-- Elementary finite Cauchy–Schwarz inequality `(u ⬝ᵥ v)² ≤ (∑ u_i²) (∑ v_i²)`. -/
theorem cauchy_schwarz_dot {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (dotProduct u v) ^ 2 ≤ (∑ i : ι, (u i) ^ 2) * (∑ i : ι, (v i) ^ 2) := by
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * (∑ i : ι, (u i) ^ 2) +
      2 * t * dotProduct u v + (∑ i : ι, (v i) ^ 2) := by
    intro t
    have h0 : 0 ≤ ∑ i : ι, (t * u i + v i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hexp : ∑ i : ι, (t * u i + v i) ^ 2 =
        t ^ 2 * (∑ i : ι, (u i) ^ 2) + 2 * t * dotProduct u v + (∑ i : ι, (v i) ^ 2) := by
      simp only [dotProduct, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · apply Finset.sum_congr rfl; intro i _; ring
        · apply Finset.sum_congr rfl; intro i _; ring
    linarith
  set A : ℝ := ∑ i : ι, (u i) ^ 2
  set B : ℝ := dotProduct u v
  set C : ℝ := ∑ i : ι, (v i) ^ 2
  by_cases hA : A = 0
  · have hu : ∀ i, u i = 0 := by
      intro i
      have hle : (u i) ^ 2 ≤ ∑ j : ι, (u j) ^ 2 :=
        Finset.single_le_sum (f := fun j => (u j) ^ 2) (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
      have hsq : (u i) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    have hB : B = 0 := by
      simp [B, dotProduct, hu]
    simp [hA, hB]
  · have hApos : 0 < A := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Ne.symm hA)
    have hmin := hq (-B / A)
    have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA]; ring
    rw [hsimp] at hmin
    have hmul : 0 ≤ A * C - B ^ 2 := by
      have := mul_nonneg hmin (le_of_lt hApos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hApos)] at this
    linarith

/-- Absolute value form of finite Cauchy–Schwarz. -/
theorem abs_dot_le_sqrt_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (∑ i : ι, (u i) ^ 2) * Real.sqrt (∑ i : ι, (v i) ^ 2) := by
  have h1 : 0 ≤ ∑ i : ι, (u i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ i : ι, (v i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [← Real.sqrt_mul h1, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (cauchy_schwarz_dot u v)

/-- Orthogonal matrices preserve squared Euclidean norms. -/
theorem ortho_mulVec_normSq {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Qᵀ * Q = 1) (w : Fin N → ℝ) :
    ∑ i : Fin N, (Q.mulVec w i) ^ 2 = ∑ k : Fin N, (w k) ^ 2 := by
  have hdot : dotProduct (Q.mulVec w) (Q.mulVec w) = dotProduct w w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hQ, Matrix.one_mulVec]
  simpa only [dotProduct, sq] using hdot

/-- Resolvent / Woodbury identity (Appendix E, eq. (793)):
`(I - B_hat)⁻¹ = (I - B)⁻¹ + (I - B)⁻¹ * (B_hat - B) * (I - B_hat)⁻¹`. -/
theorem resolvent_identity {N : ℕ} (B B_hat : Matrix (Fin N) (Fin N) ℝ)
    (hB : IsUnit (1 - B)) (hBhat : IsUnit (1 - B_hat)) :
    (1 - B_hat)⁻¹ = (1 - B)⁻¹ + (1 - B)⁻¹ * (B_hat - B) * (1 - B_hat)⁻¹ := by
  have hBdet : IsUnit (1 - B).det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hBhatdet : IsUnit (1 - B_hat).det := (Matrix.isUnit_iff_isUnit_det _).mp hBhat
  have hdiff : (1 - B) - (1 - B_hat) = B_hat - B := by abel
  have hmul : (1 - B)⁻¹ * ((1 - B) - (1 - B_hat)) * (1 - B_hat)⁻¹ =
      (1 - B_hat)⁻¹ - (1 - B)⁻¹ := by
    rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ hBdet, one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hBhatdet, mul_one]
  rw [hdiff] at hmul
  rw [hmul, add_sub_cancel]

/-- Exact mean-error identity (Appendix E, eq. (800)):
`μ_hat - μ_a = (I - B_hat)⁻¹ᵀ * (B_hat - B)ᵀ * μ_a`. -/
theorem delta_mu_identity {N : ℕ} (B B_hat : Matrix (Fin N) (Fin N) ℝ)
    (ν μ_a μ_hat : Fin N → ℝ)
    (hBhat : IsUnit (1 - B_hat))
    (hTrue : (1 - B)ᵀ.mulVec μ_a = ν)
    (hEst : (1 - B_hat)ᵀ.mulVec μ_hat = ν) :
    μ_hat - μ_a = ((1 - B_hat)⁻¹)ᵀ.mulVec ((B_hat - B)ᵀ.mulVec μ_a) := by
  have hBhatdet : IsUnit (1 - B_hat).det := (Matrix.isUnit_iff_isUnit_det _).mp hBhat
  have hinvT : ((1 - B_hat)⁻¹)ᵀ * (1 - B_hat)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hBhatdet, Matrix.transpose_one]
  have hsub : (1 - B_hat)ᵀ.mulVec (μ_hat - μ_a) = (B_hat - B)ᵀ.mulVec μ_a := by
    rw [Matrix.mulVec_sub, hEst, ← hTrue, ← Matrix.sub_mulVec, ← Matrix.transpose_sub]
    have : (1 - B) - (1 - B_hat) = B_hat - B := by abel
    rw [this]
  calc
    μ_hat - μ_a = (1 : Matrix (Fin N) (Fin N) ℝ).mulVec (μ_hat - μ_a) := by
      simp
    _ = (((1 - B_hat)⁻¹)ᵀ * (1 - B_hat)ᵀ).mulVec (μ_hat - μ_a) := by
      rw [hinvT]
    _ = ((1 - B_hat)⁻¹)ᵀ.mulVec ((1 - B_hat)ᵀ.mulVec (μ_hat - μ_a)) := by
      rw [Matrix.mulVec_mulVec]
    _ = ((1 - B_hat)⁻¹)ᵀ.mulVec ((B_hat - B)ᵀ.mulVec μ_a) := by
      rw [hsub]

/-- Every column of an invertible matrix's inverse is nonzero (so its Euclidean norm is positive). -/
theorem inv_col_normSq_pos {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : IsUnit A) (j : Fin N) :
    0 < ∑ r : Fin N, (A⁻¹ r j) ^ 2 := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hne : (fun r => A⁻¹ r j) ≠ 0 := by
    intro hzero
    have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv A hAdet) j) j
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
    have h0 : ∑ k : Fin N, A j k * A⁻¹ k j = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hk : A⁻¹ k j = 0 := congr_fun hzero k
      simp [hk]
    linarith
  have hex : ∃ r : Fin N, A⁻¹ r j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨r0, hr0⟩
  have hpos : 0 < (A⁻¹ r0 j) ^ 2 := sq_pos_of_ne_zero hr0
  have hle : (A⁻¹ r0 j) ^ 2 ≤ ∑ r : Fin N, (A⁻¹ r j) ^ 2 :=
    Finset.single_le_sum (f := fun r => (A⁻¹ r j) ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ r0)
  linarith

end MatrixAlgebra
end Routine
