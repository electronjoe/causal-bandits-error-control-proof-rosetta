import Prelude

open scoped Matrix

namespace Statements

/-- Squared Euclidean norm of a finite real vector. -/
def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, (v i) ^ 2

/-- Euclidean 2-norm of a finite real vector. -/
noncomputable def vecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (vecNormSq v)

/-- Loewner (positive semidefinite) ordering `A ⪯ B` on real square matrices. -/
def loewnerLe {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, dotProduct v (A.mulVec v) ≤ dotProduct v (B.mulVec v)

/-- Column-isolated matrix `(M)_i` agreeing with `M` on column `i` and zero elsewhere. -/
def colMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun r c => if c = i then M r i else 0

/-- Symmetric Hermitian dilation `H(M) = [[0, M], [Mᵀ, 0]]` on `Fin N ⊕ Fin N`. -/
def hermitianDilation {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 M Mᵀ 0

/-- Dilation `H_i` of the `i`-th isolated column of `M`. -/
def colDilation {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  hermitianDilation (colMatrix M i)

/-- Largest Rayleigh quotient (maximum eigenvalue for symmetric matrices). -/
noncomputable def lambdaMax {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v : ι → ℝ, vecNormSq v = 1 ∧ r = dotProduct v (H.mulVec v) }

/-- Largest singular value (spectral operator 2-norm) of a real square matrix. -/
noncomputable def sigmaMax {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ u w : Fin N → ℝ,
    vecNormSq u = 1 ∧ vecNormSq w = 1 ∧ r = dotProduct u (M.mulVec w) }

/-- Matrix-valued Bochner expectation entrywise on a probability space. -/
noncomputable def matExp {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (μ : MeasureTheory.Measure Ω) (X : Ω → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun r c => ∫ ω, X ω r c ∂μ

/-- Mutual independence of a family of random matrices under the entrywise Borel σ-algebra. -/
def IndepMatFamily {Ω : Type*} [MeasurableSpace Ω] {ι κ : Type*}
    (H : ι → Ω → Matrix κ κ ℝ) (μ : MeasureTheory.Measure Ω) : Prop :=
  ProbabilityTheory.iIndepFun (fun i ω (rc : κ × κ) => H i ω rc.1 rc.2) μ

/-- Confidence radius for the largest singular value in Lemma 2. -/
noncomputable def svRadius (N : ℕ) (δ : ℝ) (lamSum : ℝ) : ℝ :=
  2 * (((N : ℝ) ^ 2 + 2 * (N : ℝ)) ^ ((1 : ℝ) / 4)) *
    Real.sqrt (Real.log (2 * (N : ℝ) / δ) * lamSum)

/-- Confidence radius `U(X^{1:t}, a, δ)` for the reward node error in Theorem 1. -/
noncomputable def rewardRadius {N : ℕ} (invEstColN : Fin N → ℝ) (muA : Fin N → ℝ)
    (δ : ℝ) (lamSum : ℝ) : ℝ :=
  svRadius N δ lamSum * vecNorm invEstColN * vecNorm muA

end Statements
