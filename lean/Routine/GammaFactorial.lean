import Prelude

namespace Routine
namespace GammaFactorial

/-- Variance-nonnegativity proof of Jensen's inequality `(𝔼[f])² ≤ 𝔼[f²]` on any
probability space. -/
theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (f : Ω → ℝ)
    (hf : MeasureTheory.Integrable f μ)
    (hf2 : MeasureTheory.Integrable (fun ω => (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  set c : ℝ := ∫ ω, f ω ∂μ
  have h0 : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg (fun ω => sq_nonneg (f ω - c))
  have hexp : (fun ω => (f ω - c) ^ 2) =
      fun ω => (f ω) ^ 2 - (2 * c) * f ω + c ^ 2 := by
    ext ω; ring
  have h1 : MeasureTheory.Integrable (fun ω => (2 * c) * f ω) μ := hf.const_mul (2 * c)
  have h12 : MeasureTheory.Integrable (fun ω => (f ω) ^ 2 - (2 * c) * f ω) μ := hf2.sub h1
  have h2 : MeasureTheory.Integrable (fun _ : Ω => c ^ 2) μ := MeasureTheory.integrable_const (c ^ 2)
  rw [hexp, MeasureTheory.integral_add h12 h2,
      MeasureTheory.integral_sub hf2 h1,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const] at h0
  simp only [MeasureTheory.probReal_univ, one_smul] at h0
  linarith

/-- Gamma ratio identity (Appendix C, eq. (708)):
`2^m * Γ(m + N/2) / Γ(N/2) = ∏_{k=0}^{m-1} (N + 2k)` for all `N ≥ 1` and `m : ℕ`. -/
theorem gamma_ratio_eq_prod (N m : ℕ) (hN : 1 ≤ N) :
    (2 : ℝ) ^ m * Real.Gamma ((m : ℝ) + (N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2) =
      ∏ k ∈ Finset.range m, ((N : ℝ) + 2 * (k : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) / 2 := by positivity
  have hGne : Real.Gamma ((N : ℝ) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hNpos)
  induction m with
  | zero =>
    simp [hGne]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hstep : ((m + 1 : ℕ) : ℝ) + (N : ℝ) / 2 = ((m : ℝ) + (N : ℝ) / 2) + 1 := by
      push_cast; ring
    have hpos : (0 : ℝ) < (m : ℝ) + (N : ℝ) / 2 := by positivity
    rw [hstep, Real.Gamma_add_one (ne_of_gt hpos)]
    rw [pow_succ]
    field_simp [hGne]
    ring

/-- Key elementary inequality (Appendix C, eq. (713)):
`(N + 2k - 2) / k² ≤ (N + 2) / 4` for all `N ≥ 1` and `k ≥ 2`. -/
theorem term_div_sq_le (N k : ℕ) (hN : 1 ≤ N) (hk : 2 ≤ k) :
    ((N : ℝ) + 2 * (k : ℝ) - 2) / ((k : ℝ) ^ 2) ≤ ((N : ℝ) + 2) / 4 := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 4)]
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : 0 ≤ (k : ℝ) - 2 := by linarith
  have h2 : 0 ≤ ((N : ℝ) + 2) * (k : ℝ) + 2 * (N : ℝ) - 4 := by nlinarith
  have hprod : 0 ≤ ((k : ℝ) - 2) * (((N : ℝ) + 2) * (k : ℝ) + 2 * (N : ℝ) - 4) :=
    mul_nonneg h1 h2
  nlinarith

/-- Product bound (Appendix C, eq. (716)):
`∏_{k=0}^{m-1} (N + 2k) ≤ (m!)² * (4N / (N + 2)) * ((N + 2) / 4)^m` for `N ≥ 1, m ≥ 2`. -/
theorem prod_le_factorial_sq_bound (N m : ℕ) (hN : 1 ≤ N) (hm : 2 ≤ m) :
    (∏ k ∈ Finset.range m, ((N : ℝ) + 2 * (k : ℝ))) ≤
      ((Nat.factorial m : ℝ) ^ 2) * (4 * (N : ℝ) / ((N : ℝ) + 2)) *
        (((N : ℝ) + 2) / 4) ^ m := by
  have hN2pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  suffices hmain : (∏ k ∈ Finset.range m, ((N : ℝ) + 2 * (k : ℝ))) ≤
      ((Nat.factorial m : ℝ) ^ 2) * (N : ℝ) * (((N : ℝ) + 2) / 4) ^ (m - 1) by
    have hpow : (((N : ℝ) + 2) / 4) ^ m =
        (((N : ℝ) + 2) / 4) ^ (m - 1) * (((N : ℝ) + 2) / 4) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    have heq : ((Nat.factorial m : ℝ) ^ 2) * (N : ℝ) * (((N : ℝ) + 2) / 4) ^ (m - 1) =
        ((Nat.factorial m : ℝ) ^ 2) * (4 * (N : ℝ) / ((N : ℝ) + 2)) *
          ((((N : ℝ) + 2) / 4) ^ (m - 1) * (((N : ℝ) + 2) / 4)) := by
      field_simp [ne_of_gt hN2pos]
    linarith
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial_two,
      Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero, mul_one,
      Nat.reduceSub, pow_one, one_mul]
    have : (N : ℝ) * ((N : ℝ) + 2) = (2 : ℝ) ^ 2 * (N : ℝ) * (((N : ℝ) + 2) / 4) := by ring
    linarith
  | succ m hm ih =>
    rw [Finset.prod_range_succ]
    have hstep_le : (N : ℝ) + 2 * (m : ℝ) ≤
        (((m + 1 : ℕ) : ℝ) ^ 2) * (((N : ℝ) + 2) / 4) := by
      have hk : 2 ≤ m + 1 := by omega
      have hdiv := term_div_sq_le N (m + 1) hN hk
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hmul := (div_le_iff₀ hpos).mp hdiv
      have hlhs : (N : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) - 2 = (N : ℝ) + 2 * (m : ℝ) := by
        push_cast; ring
      linarith
    have hpow : (((N : ℝ) + 2) / 4) ^ m =
        (((N : ℝ) + 2) / 4) ^ (m - 1) * (((N : ℝ) + 2) / 4) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc
      (∏ k ∈ Finset.range m, ((N : ℝ) + 2 * (k : ℝ))) * ((N : ℝ) + 2 * (m : ℝ))
          ≤ (((Nat.factorial m : ℝ) ^ 2) * (N : ℝ) * (((N : ℝ) + 2) / 4) ^ (m - 1)) *
              ((((m + 1 : ℕ) : ℝ) ^ 2) * (((N : ℝ) + 2) / 4)) :=
            mul_le_mul ih hstep_le (by positivity) (by positivity)
      _ = ((Nat.factorial (m + 1) : ℝ) ^ 2) * (N : ℝ) * (((N : ℝ) + 2) / 4) ^ m := by
            rw [hpow, Nat.factorial_succ]
            push_cast
            ring

end GammaFactorial
end Routine
