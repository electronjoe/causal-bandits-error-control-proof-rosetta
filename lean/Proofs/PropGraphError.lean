import Prelude
import Statements.PropGraphError

open scoped Matrix

namespace Proofs
namespace PropGraphError

/-- Part 1 of Proposition 3: Under only false-positive errors (`P_i ⊆ P_hat_i`), the
OLS/MMSE weight estimator is conditionally unbiased. -/
theorem only_false_positives : Statements.PropGraphError.OnlyFalsePositives := by
  intro Ω Q R _ _ _ _ _ t μ _ X_S b_Q ε_tilde hUnit hInt hZero
  dsimp only
  intro u
  set b_S : Q ⊕ R → ℝ := Sum.elim b_Q (fun _ => 0)
  set P : Matrix (Q ⊕ R) (Fin t) ℝ := (X_S * X_Sᵀ)⁻¹ * X_S
  have hDet : IsUnit (X_S * X_Sᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hCancel : P * X_Sᵀ = 1 := by
    simp only [P, Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ hDet
  have hpt : (fun ω => (P.mulVec (X_Sᵀ.mulVec b_S + ε_tilde ω)) u) =
      fun ω => b_S u + ∑ s : Fin t, P u s * ε_tilde ω s := by
    ext ω
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hCancel, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct]
  rw [hpt]
  have hIntSum : MeasureTheory.Integrable (fun ω => ∑ s : Fin t, P u s * ε_tilde ω s) μ :=
    MeasureTheory.integrable_finsetSum Finset.univ (fun s _ => (hInt s).const_mul (P u s))
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_const (b_S u)) hIntSum,
      MeasureTheory.integral_const,
      MeasureTheory.integral_finsetSum Finset.univ (fun s _ => (hInt s).const_mul (P u s))]
  simp only [MeasureTheory.probReal_univ, one_smul, MeasureTheory.integral_const_mul,
    hZero, mul_zero, Finset.sum_const_zero, add_zero]

/-- Part 2 of Proposition 3: Under only false-negative errors (`P_hat_i ⊂ P_i`), the
OLS/MMSE weight estimator incurs the explicit omitted-variable bias formula. -/
theorem only_false_negatives : Statements.PropGraphError.OnlyFalseNegatives := by
  intro Ω Q R _ _ _ _ _ t μ _ X_Q X_miss b_Q b_miss ε_tilde hUnit hIntMiss hIntEps hZero
  dsimp only
  intro q
  set Ginv : Matrix Q Q ℝ := (X_Q * X_Qᵀ)⁻¹
  set P : Matrix Q (Fin t) ℝ := Ginv * X_Q
  have hDet : IsUnit (X_Q * X_Qᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hCancel : P * X_Qᵀ = 1 := by
    simp only [P, Ginv, Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ hDet
  have hpt : (fun ω => (P.mulVec (X_Qᵀ.mulVec b_Q + (X_miss ω)ᵀ.mulVec b_miss + ε_tilde ω)) q) =
      fun ω =>
        b_Q q +
        (∑ q' : Q, Ginv q q' * ∑ r : R, (X_Q * (X_miss ω)ᵀ) q' r * b_miss r) +
        (∑ s : Fin t, P q s * ε_tilde ω s) := by
    ext ω
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, hCancel, Matrix.one_mulVec]
    simp only [Pi.add_apply]
    have hmid : (P.mulVec ((X_miss ω)ᵀ.mulVec b_miss)) q =
        ∑ q' : Q, Ginv q q' * ∑ r : R, (X_Q * (X_miss ω)ᵀ) q' r * b_miss r := by
      have hassoc : P.mulVec ((X_miss ω)ᵀ.mulVec b_miss) =
          Ginv.mulVec ((X_Q * (X_miss ω)ᵀ).mulVec b_miss) := by
        simp only [P, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hassoc]
      simp [Matrix.mulVec, dotProduct]
    rw [hmid]
    simp [Matrix.mulVec, dotProduct]
  rw [hpt]
  have hIntCross : ∀ (q' : Q) (r : R),
      MeasureTheory.Integrable (fun ω => (X_Q * (X_miss ω)ᵀ) q' r) μ := by
    intro q' r
    have heq : (fun ω => (X_Q * (X_miss ω)ᵀ) q' r) =
        fun ω => ∑ s : Fin t, X_Q q' s * X_miss ω r s := by
      ext ω; simp [Matrix.mul_apply]
    rw [heq]
    exact MeasureTheory.integrable_finsetSum Finset.univ
      (fun s _ => (hIntMiss r s).const_mul (X_Q q' s))
  have hIntMid : MeasureTheory.Integrable
      (fun ω => ∑ q' : Q, Ginv q q' * ∑ r : R, (X_Q * (X_miss ω)ᵀ) q' r * b_miss r) μ := by
    apply MeasureTheory.integrable_finsetSum
    intro q' _
    apply MeasureTheory.Integrable.const_mul
    apply MeasureTheory.integrable_finsetSum
    intro r _
    exact (hIntCross q' r).mul_const (b_miss r)
  have hIntConstMid : MeasureTheory.Integrable
      (fun ω => b_Q q + ∑ q' : Q, Ginv q q' * ∑ r : R, (X_Q * (X_miss ω)ᵀ) q' r * b_miss r) μ :=
    (MeasureTheory.integrable_const (b_Q q)).add hIntMid
  have hIntNoise : MeasureTheory.Integrable (fun ω => ∑ s : Fin t, P q s * ε_tilde ω s) μ :=
    MeasureTheory.integrable_finsetSum Finset.univ (fun s _ => (hIntEps s).const_mul (P q s))
  rw [MeasureTheory.integral_add hIntConstMid hIntNoise,
      MeasureTheory.integral_add (MeasureTheory.integrable_const (b_Q q)) hIntMid,
      MeasureTheory.integral_const,
      MeasureTheory.integral_finsetSum Finset.univ (fun s _ => (hIntEps s).const_mul (P q s))]
  simp only [MeasureTheory.probReal_univ, one_smul, MeasureTheory.integral_const_mul,
    hZero, mul_zero, Finset.sum_const_zero, add_zero]
  congr 1
  rw [MeasureTheory.integral_finsetSum Finset.univ]
  · simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro q' _
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ]
    · congr 1
      apply Finset.sum_congr rfl
      intro r _
      exact MeasureTheory.integral_mul_const (b_miss r) (fun ω => (X_Q * (X_miss ω)ᵀ) q' r)
    · intro r _
      exact (hIntCross q' r).mul_const (b_miss r)
  · intro q' _
    apply MeasureTheory.Integrable.const_mul
    apply MeasureTheory.integrable_finsetSum
    intro r _
    exact (hIntCross q' r).mul_const (b_miss r)

/-- Proof of Proposition 3 (`prop:graph_error`). -/
theorem prop_graph_error : Statements.PropGraphError.Statement :=
  ⟨only_false_positives, only_false_negatives⟩

end PropGraphError
end Proofs
