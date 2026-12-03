import Prelude
import Statements.MatrixDefs
import Statements.LemMomentBound

namespace Statements
namespace LemSvBound

/-- Repaired hypotheses for Lemma 2 (`lem:sv_bound`):
- column-wise spectral Gaussian model with covariance spectral bounds `lamMax i`,
- explicit column-dilation independence (`ProbabilityTheory.iIndepFun`), which the manuscript
  invokes in Appendix D (line 734) despite ancestor-descendant coupling in general DAGs,
- explicit Gaussian-regime cap on `svRadius` (Appendix D, eq. (775)), which the manuscript
  drops from the stated lemma. -/
def SvBoundHypotheses {Ω : Type} [MeasurableSpace Ω] {N : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (ΔB : Ω → Matrix (Fin N) (Fin N) ℝ)
    (lamMax : Fin N → ℝ) (lamMaxAll : ℝ) (δ : ℝ) : Prop :=
  1 ≤ N ∧
  0 < δ ∧
  δ ≤ 2 * (N : ℝ) ∧
  0 < lamMaxAll ∧
  (∀ i : Fin N, lamMax i ≤ lamMaxAll) ∧
  0 < (∑ i : Fin N, lamMax i) ∧
  (∀ i : Fin N, LemMomentBound.IsSpectralGaussianCol μ (fun ω r => ΔB ω r i) (lamMax i)) ∧
  IndepMatFamily (fun i ω => colDilation (ΔB ω) i) μ ∧
  (∀ i : Fin N, matExp μ (fun ω => colDilation (ΔB ω) i) = 0) ∧
  (∀ (i : Fin N) (m : ℕ) (r c : Fin N ⊕ Fin N), 2 ≤ m →
    MeasureTheory.Integrable (fun ω => ((colDilation (ΔB ω) i) ^ m) r c) μ) ∧
  svRadius N δ (∑ i : Fin N, lamMax i) ≤
    Real.sqrt (4 * (N : ℝ) / lamMaxAll) * (∑ i : Fin N, lamMax i)

/-- Lemma 2 (`lem:sv_bound`, repaired with explicit independence and Gaussian-regime
constraint): High-probability upper bound on the largest singular value `σ_max(ΔB_a^t)`. -/
def Statement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (N : ℕ)
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ΔB : Ω → Matrix (Fin N) (Fin N) ℝ)
    (lamMax : Fin N → ℝ) (lamMaxAll : ℝ) (δ : ℝ),
    SvBoundHypotheses μ ΔB lamMax lamMaxAll δ →
    μ { ω | svRadius N δ (∑ i : Fin N, lamMax i) ≤ sigmaMax (ΔB ω) } ≤
      ENNReal.ofReal δ

end LemSvBound
end Statements
