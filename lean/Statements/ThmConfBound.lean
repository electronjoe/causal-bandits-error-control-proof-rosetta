import Prelude
import Statements.MatrixDefs
import Statements.LemSvBound

open scoped Matrix

namespace Statements
namespace ThmConfBound

/-- Theorem 1 (`thm:conf_bound`, repaired with explicit invertibility of `I - B_hat`,
nonzero true mean `μ_a ≠ 0` to avoid the `0 ≥ 0` boundary degeneracy, and the repaired
Lemma 2 hypotheses): High-probability upper bound on the expected-reward estimation error
`|[Δμ_a^t]_N|`. -/
def Statement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (N : ℕ) (hN : 1 ≤ N)
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (B : Matrix (Fin N) (Fin N) ℝ)
    (B_hat : Ω → Matrix (Fin N) (Fin N) ℝ)
    (ν μ_a : Fin N → ℝ)
    (μ_hat : Ω → Fin N → ℝ)
    (lamMax : Fin N → ℝ) (lamMaxAll : ℝ) (δ : ℝ),
    IsUnit (1 - B) →
    (∀ ω, IsUnit (1 - B_hat ω)) →
    (1 - B)ᵀ.mulVec μ_a = ν →
    (∀ ω, (1 - B_hat ω)ᵀ.mulVec (μ_hat ω) = ν) →
    μ_a ≠ 0 →
    LemSvBound.SvBoundHypotheses μ (fun ω => B_hat ω - B) lamMax lamMaxAll δ →
    let lastIdx : Fin N := ⟨N - 1, by omega⟩
    let invEstColN : Ω → Fin N → ℝ := fun ω r => (1 - B_hat ω)⁻¹ r lastIdx
    let Δμ : Ω → Fin N → ℝ := fun ω => μ_hat ω - μ_a
    μ { ω | rewardRadius (invEstColN ω) μ_a δ (∑ i : Fin N, lamMax i) ≤ |Δμ ω lastIdx| } ≤
      ENNReal.ofReal δ

end ThmConfBound
end Statements
