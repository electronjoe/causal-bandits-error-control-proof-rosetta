import Prelude
import Statements.LemMomentBound
import Routine.GammaFactorial
import Routine.MatrixAlgebra

open scoped Matrix

namespace Proofs
namespace LemMomentBound

/-- Proof of Lemma 1 (`lem:moment_bound`), repaired to hold for singular PSD covariance
matrices `Φ = Q diag(d) Qᵀ` without inverting `diag(d)`. -/
theorem lem_moment_bound : Statements.LemMomentBound.Statement := by
  intro Ω _ N m μ _ v lamMax hN hm hModel
  rcases hModel with ⟨hLamNonneg, Q, d, Z, hQ, hd, hv, hMom⟩
  rcases hMom m hm with ⟨hIntNorm, hIntSq, hIntZ, hChiMom⟩
  -- Step 1: Pointwise spectral domination `‖v ω‖² ≤ lamMax * ‖Z ω‖²` without inverting `d`
  have hDom : ∀ ω, Statements.vecNormSq (v ω) ≤ lamMax * Statements.vecNormSq (Z ω) := by
    intro ω
    rw [hv ω]
    unfold Statements.vecNormSq
    rw [Routine.MatrixAlgebra.ortho_mulVec_normSq Q hQ]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [mul_pow, Real.sq_sqrt (hd k).1]
    exact mul_le_mul_of_nonneg_right (hd k).2 (sq_nonneg (Z ω k))
  -- Step 2: Raise to `m`-th power and integrate
  have hPowDom : ∀ ω, (Statements.vecNormSq (v ω)) ^ m ≤
      lamMax ^ m * (Statements.vecNormSq (Z ω)) ^ m := by
    intro ω
    rw [← mul_pow]
    have hv0 : 0 ≤ Statements.vecNormSq (v ω) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    exact pow_le_pow_left₀ hv0 (hDom ω) m
  have hIntBound : ∫ ω, (Statements.vecNormSq (v ω)) ^ m ∂μ ≤
      lamMax ^ m * ((2 : ℝ) ^ m * Real.Gamma ((m : ℝ) + (N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2)) := by
    rw [← hChiMom, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono hIntSq (hIntZ.const_mul (lamMax ^ m)) hPowDom
  -- Step 3: Jensen's inequality `(𝔼[‖v‖^m])² ≤ 𝔼[(‖v‖²)^m]`
  have hSqEq : (fun ω => ((Statements.vecNorm (v ω)) ^ m) ^ 2) =
      fun ω => (Statements.vecNormSq (v ω)) ^ m := by
    ext ω
    rw [← pow_mul, mul_comm m 2, pow_mul]
    unfold Statements.vecNorm
    have hv0 : 0 ≤ Statements.vecNormSq (v ω) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rw [Real.sq_sqrt hv0]
  have hJensen : (∫ ω, (Statements.vecNorm (v ω)) ^ m ∂μ) ^ 2 ≤
      ∫ ω, (Statements.vecNormSq (v ω)) ^ m ∂μ := by
    have hIntNormSq : MeasureTheory.Integrable (fun ω => ((Statements.vecNorm (v ω)) ^ m) ^ 2) μ := by
      rwa [hSqEq]
    have hJ := Routine.GammaFactorial.sq_integral_le_integral_sq μ
      (fun ω => (Statements.vecNorm (v ω)) ^ m) hIntNorm hIntNormSq
    rwa [hSqEq] at hJ
  -- Step 4: Gamma-ratio identity + factorial product bound
  have hGamma : (2 : ℝ) ^ m * Real.Gamma ((m : ℝ) + (N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2) ≤
      ((Nat.factorial m : ℝ) ^ 2) * (4 * (N : ℝ) / ((N : ℝ) + 2)) *
        (((N : ℝ) + 2) / 4) ^ m := by
    rw [Routine.GammaFactorial.gamma_ratio_eq_prod N m hN]
    exact Routine.GammaFactorial.prod_le_factorial_sq_bound N m hN hm
  -- Step 5: Combine and take square roots
  set RHS : ℝ := (Nat.factorial m : ℝ) * Real.sqrt (4 * (N : ℝ) / ((N : ℝ) + 2)) *
      (lamMax * (((N : ℝ) + 2) / 4)) ^ ((m : ℝ) / 2)
  have hRHS_nonneg : 0 ≤ RHS := by positivity
  have hRHS_sq : RHS ^ 2 =
      lamMax ^ m * (((Nat.factorial m : ℝ) ^ 2) * (4 * (N : ℝ) / ((N : ℝ) + 2)) *
        (((N : ℝ) + 2) / 4) ^ m) := by
    have hBaseNonneg : 0 ≤ lamMax * (((N : ℝ) + 2) / 4) := by positivity
    have hFracNonneg : 0 ≤ 4 * (N : ℝ) / ((N : ℝ) + 2) := by positivity
    have hrpow : ((lamMax * (((N : ℝ) + 2) / 4)) ^ ((m : ℝ) / 2)) ^ 2 =
        (lamMax * (((N : ℝ) + 2) / 4)) ^ m := by
      rw [← Real.rpow_natCast ((lamMax * (((N : ℝ) + 2) / 4)) ^ ((m : ℝ) / 2)) 2,
          ← Real.rpow_mul hBaseNonneg]
      have h2 : ((m : ℝ) / 2) * (2 : ℕ) = (m : ℝ) := by push_cast; ring
      rw [h2, Real.rpow_natCast]
    dsimp only [RHS]
    rw [mul_pow, mul_pow, Real.sq_sqrt hFracNonneg, hrpow, mul_pow]
    ring
  have hSqLe : (∫ ω, (Statements.vecNorm (v ω)) ^ m ∂μ) ^ 2 ≤ RHS ^ 2 := by
    rw [hRHS_sq]
    calc
      (∫ ω, (Statements.vecNorm (v ω)) ^ m ∂μ) ^ 2
          ≤ ∫ ω, (Statements.vecNormSq (v ω)) ^ m ∂μ := hJensen
      _ ≤ lamMax ^ m * ((2 : ℝ) ^ m * Real.Gamma ((m : ℝ) + (N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2)) :=
            hIntBound
      _ ≤ lamMax ^ m * (((Nat.factorial m : ℝ) ^ 2) * (4 * (N : ℝ) / ((N : ℝ) + 2)) *
            (((N : ℝ) + 2) / 4) ^ m) :=
            mul_le_mul_of_nonneg_left hGamma (pow_nonneg hLamNonneg m)
  have hIntNonneg : 0 ≤ ∫ ω, (Statements.vecNorm (v ω)) ^ m ∂μ :=
    MeasureTheory.integral_nonneg (fun ω => pow_nonneg (Real.sqrt_nonneg _) m)
  nlinarith

end LemMomentBound
end Proofs
