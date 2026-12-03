import Prelude
import Statements.MatrixDefs

open scoped Matrix

namespace Statements
namespace MatrixBernstein

/-- External prerequisite: Tropp (2012), Theorem 6.2 (Matrix Bernstein inequality for
independent sub-exponential self-adjoint random matrices in the Gaussian regime
`0 ≤ ξ ≤ σ² / R`, specialized to `2N × 2N` real symmetric matrices with scalar variance
proxies `A_i² = a_i² I`). -/
def TroppSubExpBernstein : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (N : ℕ)
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (H : Fin N → Ω → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (R : ℝ) (aSq : Fin N → ℝ) (ξ : ℝ),
    1 ≤ N →
    0 < R →
    (∀ i, 0 ≤ aSq i) →
    0 < (∑ i : Fin N, aSq i) →
    (∀ i ω, (H i ω)ᵀ = H i ω) →
    IndepMatFamily H μ →
    (∀ i, matExp μ (H i) = 0) →
    (∀ (i : Fin N) (m : ℕ), 2 ≤ m →
      loewnerLe (matExp μ (fun ω => (H i ω) ^ m))
        (((Nat.factorial m : ℝ) / 2 * R ^ (m - 2) * aSq i) •
          (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))) →
    0 ≤ ξ →
    ξ ≤ (∑ i : Fin N, aSq i) / R →
    μ { ω | ξ ≤ lambdaMax (∑ i : Fin N, H i ω) } ≤
      ENNReal.ofReal ((2 * (N : ℝ)) * Real.exp (-(ξ ^ 2) / (4 * (∑ i : Fin N, aSq i))))

end MatrixBernstein
end Statements
