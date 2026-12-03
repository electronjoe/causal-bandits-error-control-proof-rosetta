import Prelude
import Statements.MatrixDefs

open scoped Matrix

namespace Statements
namespace LemMomentBound

/-- Spectral Gaussian model for a column weight-error vector `v : Ω → Fin N → ℝ` with
positive semidefinite covariance `Φ = Q diag(d) Qᵀ` bounded by `lamMax` (allowing singular
`Φ` of rank `< N`, which repairs the manuscript's use of `Λ_i^{-1/2}`). -/
def IsSpectralGaussianCol {Ω : Type} [MeasurableSpace Ω] {N : ℕ}
    (μ : MeasureTheory.Measure Ω) (v : Ω → Fin N → ℝ) (lamMax : ℝ) : Prop :=
  0 ≤ lamMax ∧
  ∃ (Q : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) (Z : Ω → Fin N → ℝ),
    Qᵀ * Q = 1 ∧
    (∀ k : Fin N, 0 ≤ d k ∧ d k ≤ lamMax) ∧
    (∀ ω, v ω = Q.mulVec (fun k => Real.sqrt (d k) * Z ω k)) ∧
    (∀ m : ℕ, 2 ≤ m →
      MeasureTheory.Integrable (fun ω => (vecNorm (v ω)) ^ m) μ ∧
      MeasureTheory.Integrable (fun ω => (vecNormSq (v ω)) ^ m) μ ∧
      MeasureTheory.Integrable (fun ω => (vecNormSq (Z ω)) ^ m) μ ∧
      ∫ ω, (vecNormSq (Z ω)) ^ m ∂μ =
        (2 : ℝ) ^ m * Real.Gamma ((m : ℝ) + (N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2))

/-- Lemma 1 (`lem:moment_bound`): For `N ≥ 1` and `m ≥ 2`, the `m`-th moment of the Euclidean
norm of a zero-mean Gaussian weight error column with covariance eigenvalues bounded by
`lamMax` satisfies the sub-exponential factorial growth bound. -/
def Statement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (N m : ℕ)
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (v : Ω → Fin N → ℝ) (lamMax : ℝ),
    1 ≤ N →
    2 ≤ m →
    IsSpectralGaussianCol μ v lamMax →
    ∫ ω, (vecNorm (v ω)) ^ m ∂μ ≤
      (Nat.factorial m : ℝ) * Real.sqrt (4 * (N : ℝ) / ((N : ℝ) + 2)) *
        (lamMax * (((N : ℝ) + 2) / 4)) ^ ((m : ℝ) / 2)

end LemMomentBound
end Statements
