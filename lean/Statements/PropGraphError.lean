import Prelude

open scoped Matrix

namespace Statements
namespace PropGraphError

/-- Part 1 of Proposition 3 (only false-positive errors, `P_i ⊆ P_hat_i`):
given a full-rank conditioned design matrix `X_S` on `Q ⊕ R` (true parents `Q` plus
false-positive non-parents `R`), zero-padded true weights `b_S`, and conditionally zero-mean
exogenous noise `ε_tilde`, the OLS/MMSE weight estimator is conditionally unbiased. -/
def OnlyFalsePositives : Prop :=
  ∀ {Ω Q R : Type} [MeasurableSpace Ω] [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
    (t : ℕ) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X_S : Matrix (Q ⊕ R) (Fin t) ℝ)
    (b_Q : Q → ℝ)
    (ε_tilde : Ω → Fin t → ℝ),
    IsUnit (X_S * X_Sᵀ) →
    (∀ s : Fin t, MeasureTheory.Integrable (fun ω => ε_tilde ω s) μ) →
    (∀ s : Fin t, ∫ ω, ε_tilde ω s ∂μ = 0) →
    let b_S : Q ⊕ R → ℝ := Sum.elim b_Q (fun _ => 0)
    let X_i : Ω → Fin t → ℝ := fun ω => X_Sᵀ.mulVec b_S + ε_tilde ω
    let b_hat : Ω → Q ⊕ R → ℝ := fun ω => ((X_S * X_Sᵀ)⁻¹ * X_S).mulVec (X_i ω)
    ∀ u : Q ⊕ R, ∫ ω, b_hat ω u ∂μ = b_S u

/-- Part 2 of Proposition 3 (only false-negative errors, `P_hat_i ⊂ P_i`):
given a full-rank conditioned design matrix `X_Q` on retained parents `Q`, integrable
observations `X_miss` on omitted parents `R = P_i \ P_hat_i`, and conditionally zero-mean
exogenous noise `ε_tilde`, the conditional expectation of the OLS/MMSE weight estimator equals
the true retained weights plus the omitted-variable bias term. -/
def OnlyFalseNegatives : Prop :=
  ∀ {Ω Q R : Type} [MeasurableSpace Ω] [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
    (t : ℕ) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X_Q : Matrix Q (Fin t) ℝ)
    (X_miss : Ω → Matrix R (Fin t) ℝ)
    (b_Q : Q → ℝ)
    (b_miss : R → ℝ)
    (ε_tilde : Ω → Fin t → ℝ),
    IsUnit (X_Q * X_Qᵀ) →
    (∀ (r : R) (s : Fin t), MeasureTheory.Integrable (fun ω => X_miss ω r s) μ) →
    (∀ s : Fin t, MeasureTheory.Integrable (fun ω => ε_tilde ω s) μ) →
    (∀ s : Fin t, ∫ ω, ε_tilde ω s ∂μ = 0) →
    let X_i : Ω → Fin t → ℝ := fun ω =>
      X_Qᵀ.mulVec b_Q + (X_miss ω)ᵀ.mulVec b_miss + ε_tilde ω
    let b_hat : Ω → Q → ℝ := fun ω => ((X_Q * X_Qᵀ)⁻¹ * X_Q).mulVec (X_i ω)
    let crossExp : Matrix Q R ℝ := fun q r => ∫ ω, (X_Q * (X_miss ω)ᵀ) q r ∂μ
    ∀ q : Q, ∫ ω, b_hat ω q ∂μ =
      b_Q q + ((X_Q * X_Qᵀ)⁻¹.mulVec (crossExp.mulVec b_miss)) q

/-- Proposition 3 (`prop:graph_error`): Asymmetric effect of false-positive-only vs.
false-negative-only graph errors under MMSE (OLS) edge-weight estimation. -/
def Statement : Prop :=
  OnlyFalsePositives ∧ OnlyFalseNegatives

end PropGraphError
end Statements
