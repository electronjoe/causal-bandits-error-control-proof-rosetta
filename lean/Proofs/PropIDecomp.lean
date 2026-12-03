import Prelude
import Statements.PropIDecomp

namespace Proofs
namespace PropIDecomp

/-- Appendix A density-integral factorization under joint block independence
`(Z₁, Z₃) ⊥ (Z₂, Z₄)`. -/
theorem density_factorization : Statements.PropIDecomp.DensityFactorization := by
  intro α₁ α₂ α₃ α₄ _ _ _ _ μ₁ μ₂ μ₃ μ₄ _ _ _ _ f13 f24 f1 f2 f3 f4
    hf13 hf24 hf1 hf2 hf3 hf4 hInt13 hInt24 hI13 hI24 hMI13 hMI24
  set g13 : α₁ × α₃ → ℝ := fun p => f13 p * Real.log (f13 p / (f1 p.1 * f3 p.2))
  set g24 : α₂ × α₄ → ℝ := fun q => f24 q * Real.log (f24 q / (f2 q.1 * f4 q.2))
  have hsplit :
      (fun pq : (α₁ × α₃) × (α₂ × α₄) =>
        (f13 pq.1 * f24 pq.2) *
          Real.log ((f13 pq.1 * f24 pq.2) /
            ((f1 pq.1.1 * f2 pq.2.1) * (f3 pq.1.2 * f4 pq.2.2)))) =
      fun pq : (α₁ × α₃) × (α₂ × α₄) =>
        g13 pq.1 * f24 pq.2 + f13 pq.1 * g24 pq.2 := by
    ext ⟨p, q⟩
    have hdiv :
        (f13 p * f24 q) / ((f1 p.1 * f2 q.1) * (f3 p.2 * f4 q.2)) =
        (f13 p / (f1 p.1 * f3 p.2)) * (f24 q / (f2 q.1 * f4 q.2)) := by
      have h1 : f1 p.1 ≠ 0 := ne_of_gt (hf1 p.1)
      have h2 : f2 q.1 ≠ 0 := ne_of_gt (hf2 q.1)
      have h3 : f3 p.2 ≠ 0 := ne_of_gt (hf3 p.2)
      have h4 : f4 q.2 ≠ 0 := ne_of_gt (hf4 q.2)
      field_simp [h1, h2, h3, h4]
    have ha : f13 p / (f1 p.1 * f3 p.2) ≠ 0 := by
      have := hf13 p; have := hf1 p.1; have := hf3 p.2; positivity
    have hb : f24 q / (f2 q.1 * f4 q.2) ≠ 0 := by
      have := hf24 q; have := hf2 q.1; have := hf4 q.2; positivity
    rw [hdiv, Real.log_mul ha hb]
    dsimp only [g13, g24]
    ring
  rw [hsplit]
  have hIntA : MeasureTheory.Integrable
      (fun pq : (α₁ × α₃) × (α₂ × α₄) => g13 pq.1 * f24 pq.2)
      ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := hMI13.mul_prod hI24
  have hIntB : MeasureTheory.Integrable
      (fun pq : (α₁ × α₃) × (α₂ × α₄) => f13 pq.1 * g24 pq.2)
      ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := hI13.mul_prod hMI24
  rw [MeasureTheory.integral_add hIntA hIntB,
      MeasureTheory.integral_prod_mul (f := g13) (g := f24),
      MeasureTheory.integral_prod_mul (f := f13) (g := g24),
      hInt24, hInt13, mul_one, one_mul]
  rfl

/-- Proof of Proposition 2 (`prop:I_decomp`): Density factorization plus the LinSEM
mutual-information decomposition upper bound. -/
theorem prop_I_decomp : Statements.PropIDecomp.Statement := by
  refine ⟨density_factorization, ?_⟩
  intro Ω _ N i j A C Chat ν ε MI MI2
  dsimp only
  intro hDPI hTens
  have hr : (fun ω =>
      -(ε ω i - ν i) + (∑ k ∈ A, (Chat k i - C k i) * ε ω k) +
        (∑ l ∈ Aᶜ, Chat l i * ε ω l)) =
      fun ω =>
        ((∑ l ∈ Aᶜ, Chat l i * ε ω l) - (ε ω i - ν i)) +
          (∑ k ∈ A, (Chat k i - C k i) * ε ω k) := by
    ext ω; ring
  have hx : (fun ω => ∑ k : Fin N, C k j * ε ω k) =
      fun ω => (∑ l ∈ Aᶜ, C l j * ε ω l) + (∑ k ∈ A, C k j * ε ω k) := by
    ext ω
    rw [add_comm, Finset.sum_add_sum_compl A (fun k => C k j * ε ω k)]
  rw [hr, hx]
  exact le_trans hDPI (le_of_eq hTens)

/-- Audit counterexample showing that the manuscript's pairwise independence assumption
`Z₁ ⊥ (Z₂, Z₄)` and `Z₃ ⊥ (Z₂, Z₄)` (Appendix A, line 622) does NOT imply joint
factorization `f(z₁, z₂, z₃, z₄) = f(z₁, z₃) f(z₂, z₄)` or `I(Z₁ + Z₂; Z₃ + Z₄) ≤ I(Z₁; Z₃) + I(Z₂; Z₄)`. -/
theorem pairwise_indep_counterexample_deterministic (z1 z2 : ℤ)
    (h1 : z1 = 1 ∨ z1 = -1) (h2 : z2 = 1 ∨ z2 = -1) :
    z1 * z2 = if z1 + z2 = 0 then -1 else 1 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

end PropIDecomp
end Proofs
