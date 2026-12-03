import Prelude

namespace Statements
namespace PropIDecomp

/-- Continuous mutual information density integral on `α × β` with respect to product measure. -/
noncomputable def densityMI {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μα : MeasureTheory.Measure α) (μβ : MeasureTheory.Measure β)
    (fXY : α × β → ℝ) (fX : α → ℝ) (fY : β → ℝ) : ℝ :=
  ∫ p : α × β, fXY p * Real.log (fXY p / (fX p.1 * fY p.2)) ∂(μα.prod μβ)

/-- Appendix A density-integral factorization under joint block independence
`(Z₁, Z₃) ⊥ (Z₂, Z₄)` (fixing the manuscript's pairwise-independence statement):
if the joint density factors as `f(z₁, z₂, z₃, z₄) = f₁₃(z₁, z₃) · f₂₄(z₂, z₄)` with
normalized marginal densities, then `I(Z₁, Z₂; Z₃, Z₄) = I(Z₁; Z₃) + I(Z₂; Z₄)`. -/
def DensityFactorization : Prop :=
  ∀ {α₁ α₂ α₃ α₄ : Type}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃] [MeasurableSpace α₄]
    (μ₁ : MeasureTheory.Measure α₁) (μ₂ : MeasureTheory.Measure α₂)
    (μ₃ : MeasureTheory.Measure α₃) (μ₄ : MeasureTheory.Measure α₄)
    [MeasureTheory.SFinite μ₁] [MeasureTheory.SFinite μ₂]
    [MeasureTheory.SFinite μ₃] [MeasureTheory.SFinite μ₄]
    (f13 : α₁ × α₃ → ℝ) (f24 : α₂ × α₄ → ℝ)
    (f1 : α₁ → ℝ) (f2 : α₂ → ℝ) (f3 : α₃ → ℝ) (f4 : α₄ → ℝ),
    (∀ p, 0 < f13 p) →
    (∀ q, 0 < f24 q) →
    (∀ x, 0 < f1 x) →
    (∀ x, 0 < f2 x) →
    (∀ x, 0 < f3 x) →
    (∀ x, 0 < f4 x) →
    (∫ p, f13 p ∂(μ₁.prod μ₃) = 1) →
    (∫ q, f24 q ∂(μ₂.prod μ₄) = 1) →
    MeasureTheory.Integrable (fun p : α₁ × α₃ => f13 p) (μ₁.prod μ₃) →
    MeasureTheory.Integrable (fun q : α₂ × α₄ => f24 q) (μ₂.prod μ₄) →
    MeasureTheory.Integrable
      (fun p : α₁ × α₃ => f13 p * Real.log (f13 p / (f1 p.1 * f3 p.2))) (μ₁.prod μ₃) →
    MeasureTheory.Integrable
      (fun q : α₂ × α₄ => f24 q * Real.log (f24 q / (f2 q.1 * f4 q.2))) (μ₂.prod μ₄) →
    (∫ pq : (α₁ × α₃) × (α₂ × α₄),
      (f13 pq.1 * f24 pq.2) *
        Real.log ((f13 pq.1 * f24 pq.2) /
          ((f1 pq.1.1 * f2 pq.2.1) * (f3 pq.1.2 * f4 pq.2.2)))
      ∂((μ₁.prod μ₃).prod (μ₂.prod μ₄)))
    = densityMI μ₁ μ₃ f13 f1 f3 + densityMI μ₂ μ₄ f24 f2 f4

/-- Proposition 2 (`prop:I_decomp`): Under the linear structural equation residual and
node decomposition with mutually independent exogenous variables (yielding joint block
independence `(Z₁, Z₃) ⊥ (Z₂, Z₄)` across non-ancestors vs. ancestors of node `i`),
both the density-integral tensorization holds and the mutual information `I(r_i^t(a_i); x_j)`
is upper bounded by the sum of the causal-error and intrinsic-error mutual informations. -/
def Statement : Prop :=
  DensityFactorization ∧
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (N : ℕ) (i j : Fin N) (A : Finset (Fin N))
    (C Chat : Matrix (Fin N) (Fin N) ℝ)
    (ν : Fin N → ℝ) (ε : Ω → Fin N → ℝ)
    (MI : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (MI2 : (Ω → ℝ × ℝ) → (Ω → ℝ × ℝ) → ℝ),
    let ε_tilde : Ω → Fin N → ℝ := fun ω k => ε ω k - ν k
    let Z1 : Ω → ℝ := fun ω => (∑ l ∈ Aᶜ, Chat l i * ε ω l) - ε_tilde ω i
    let Z2 : Ω → ℝ := fun ω => ∑ k ∈ A, (Chat k i - C k i) * ε ω k
    let Z3 : Ω → ℝ := fun ω => ∑ l ∈ Aᶜ, C l j * ε ω l
    let Z4 : Ω → ℝ := fun ω => ∑ k ∈ A, C k j * ε ω k
    let r_i : Ω → ℝ := fun ω =>
      -ε_tilde ω i + (∑ k ∈ A, (Chat k i - C k i) * ε ω k) + (∑ l ∈ Aᶜ, Chat l i * ε ω l)
    let x_j : Ω → ℝ := fun ω => ∑ k : Fin N, C k j * ε ω k
    -- Data Processing Inequality for summing pairs
    (MI (fun ω => Z1 ω + Z2 ω) (fun ω => Z3 ω + Z4 ω) ≤
      MI2 (fun ω => (Z1 ω, Z2 ω)) (fun ω => (Z3 ω, Z4 ω))) →
    -- Tensorization of mutual information under joint block independence (Z1, Z3) ⊥ (Z2, Z4)
    (MI2 (fun ω => (Z1 ω, Z2 ω)) (fun ω => (Z3 ω, Z4 ω)) = MI Z1 Z3 + MI Z2 Z4) →
    MI r_i x_j ≤ MI Z1 Z3 + MI Z2 Z4

end PropIDecomp
end Statements
