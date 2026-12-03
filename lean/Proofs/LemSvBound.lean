import Prelude
import Statements.MatrixDefs
import Statements.LemMomentBound
import Statements.MatrixBernstein
import Statements.LemSvBound
import Routine.MatrixAlgebra

open scoped Matrix

namespace Proofs
namespace LemSvBound

/-- Column isolation sums back to the original matrix. -/
theorem sum_colMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ∑ i : Fin N, Statements.colMatrix M i = M := by
  ext r c
  simp [Statements.colMatrix, Matrix.sum_apply]

/-- Hermitian dilation splits linearly across columns: `H(M) = ∑_i H_i`. -/
theorem hermitianDilation_eq_sum_colDilation {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Statements.hermitianDilation M = ∑ i : Fin N, Statements.colDilation M i := by
  ext a b
  cases a <;> cases b <;>
    simp [Statements.hermitianDilation, Statements.colDilation, Statements.colMatrix,
          Matrix.fromBlocks, Matrix.sum_apply]

/-- Every column dilation `H_i` is symmetric. -/
theorem colDilation_transpose {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    (Statements.colDilation M i)ᵀ = Statements.colDilation M i := by
  ext a b
  cases a <;> cases b <;>
    simp [Statements.colDilation, Statements.hermitianDilation, Matrix.fromBlocks]

/-- Block formula for `H_i^2` (Appendix D, eq. (743)). -/
theorem colDilation_sq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    (Statements.colDilation M i) ^ 2 =
      Matrix.fromBlocks
        (Statements.colMatrix M i * (Statements.colMatrix M i)ᵀ) 0
        0 ((Statements.colMatrix M i)ᵀ * Statements.colMatrix M i) := by
  rw [sq]
  simp only [Statements.colDilation, Statements.hermitianDilation, Matrix.fromBlocks_multiply,
    zero_mul, mul_zero, zero_add, add_zero]

/-- Cubic recursion `H_i^3 = ‖c_i‖₂² • H_i` (implies Appendix D, eq. (749)). -/
theorem colDilation_cube {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    (Statements.colDilation M i) ^ 3 =
      Statements.vecNormSq (fun r => M r i) • Statements.colDilation M i := by
  have hpow : (Statements.colDilation M i) ^ 3 =
      (Statements.colDilation M i) ^ 2 * Statements.colDilation M i := by
    rw [pow_succ]
  rw [hpow, colDilation_sq]
  simp only [Statements.colDilation, Statements.hermitianDilation, Matrix.fromBlocks_multiply,
    zero_mul, mul_zero, zero_add, add_zero]
  ext a b
  cases a with
  | inl r =>
    cases b with
    | inl c => simp [Matrix.fromBlocks]
    | inr c =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Statements.colMatrix, Statements.vecNormSq]
      by_cases hc : c = i
      · subst hc
        simp only [ite_true]
        have hsum : ∑ x : Fin N, (∑ k : Fin N, (if k = c then M r c else 0) *
            (if k = c then M x c else 0)) * M x c =
            (∑ x : Fin N, (M x c) ^ 2) * M r c := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring
        exact hsum
      · simp [hc]
  | inr r =>
    cases b with
    | inl c =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Statements.colMatrix, Statements.vecNormSq]
      by_cases hr : r = i
      · subst hr
        simp only [ite_true]
        have hsum : ∑ x : Fin N, (∑ k : Fin N, M k r * (if x = r then M k r else 0)) *
            (if x = r then M c r else 0) =
            (∑ k : Fin N, (M k r) ^ 2) * M c r := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          ring
        exact hsum
      · simp [hr]
    | inr c => simp [Matrix.fromBlocks]

/-- Quadratic-form bound for `m = 1`: `v ⬝ᵥ H_i v ≤ ‖c_i‖₂ * ‖v‖₂²`. -/
theorem colDilation_loewner_one {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    (v : Fin N ⊕ Fin N → ℝ) :
    dotProduct v ((Statements.colDilation M i).mulVec v) ≤
      Statements.vecNorm (fun r => M r i) * Statements.vecNormSq v := by
  set c : Fin N → ℝ := fun r => M r i
  set x : Fin N → ℝ := fun r => v (Sum.inl r)
  set y : Fin N → ℝ := fun r => v (Sum.inr r)
  have hnormSq : Statements.vecNormSq v =
      (∑ r : Fin N, (x r) ^ 2) + (∑ r : Fin N, (y r) ^ 2) := by
    simp [Statements.vecNormSq, Fintype.sum_sum_type, x, y]
  have hquad : dotProduct v ((Statements.colDilation M i).mulVec v) =
      2 * (dotProduct x c) * y i := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Statements.colDilation, Statements.hermitianDilation, Statements.colMatrix,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.transpose_apply, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, x, y, c]
    have h1 : ∑ a : Fin N, v (Sum.inl a) * ∑ b : Fin N, (if b = i then M a i else 0) * v (Sum.inr b) =
        (∑ a : Fin N, v (Sum.inl a) * M a i) * v (Sum.inr i) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have h2 : ∑ a : Fin N, v (Sum.inr a) * ∑ b : Fin N, (if a = i then M b i else 0) * v (Sum.inl b) =
        (∑ b : Fin N, v (Sum.inl b) * M b i) * v (Sum.inr i) := by
      have hite : ∀ a : Fin N, v (Sum.inr a) * ∑ b : Fin N, (if a = i then M b i else 0) * v (Sum.inl b) =
          if a = i then v (Sum.inr i) * ∑ b : Fin N, M b i * v (Sum.inl b) else 0 := by
        intro a
        by_cases ha : a = i
        · subst ha; simp
        · simp [ha]
      simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _; ring
    rw [h1, h2]
    ring
  rw [hquad, hnormSq]
  have hCS := Routine.MatrixAlgebra.abs_dot_le_sqrt_mul x c
  have h1 : 2 * (dotProduct x c) * y i ≤ 2 * |dotProduct x c| * |y i| := by
    have habs : dotProduct x c * y i ≤ |dotProduct x c| * |y i| := by
      rw [← abs_mul]; exact le_abs_self _
    linarith
  have h2 : 2 * |dotProduct x c| * |y i| ≤
      2 * (Real.sqrt (∑ r : Fin N, (x r) ^ 2) * Statements.vecNorm c) * |y i| := by
    have hy0 : 0 ≤ |y i| := abs_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hCS hy0
    unfold Statements.vecNorm Statements.vecNormSq
    linarith
  have hAMGM : 2 * Real.sqrt (∑ r : Fin N, (x r) ^ 2) * |y i| ≤
      (∑ r : Fin N, (x r) ^ 2) + (y i) ^ 2 := by
    have hx0 : 0 ≤ ∑ r : Fin N, (x r) ^ 2 := Finset.sum_nonneg (fun r _ => sq_nonneg _)
    have hsq : 0 ≤ (Real.sqrt (∑ r : Fin N, (x r) ^ 2) - |y i|) ^ 2 := sq_nonneg _
    have hsqx : (Real.sqrt (∑ r : Fin N, (x r) ^ 2)) ^ 2 = ∑ r : Fin N, (x r) ^ 2 :=
      Real.sq_sqrt hx0
    have hsqy : |y i| ^ 2 = (y i) ^ 2 := sq_abs (y i)
    nlinarith
  have hyi : (y i) ^ 2 ≤ ∑ r : Fin N, (y r) ^ 2 :=
    Finset.single_le_sum (f := fun r => (y r) ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ i)
  have hc0 : 0 ≤ Statements.vecNorm c := Real.sqrt_nonneg _
  nlinarith

/-- Quadratic-form bound for `m = 2`: `v ⬝ᵥ H_i² v ≤ ‖c_i‖₂² * ‖v‖₂²`. -/
theorem colDilation_loewner_two {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    (v : Fin N ⊕ Fin N → ℝ) :
    dotProduct v (((Statements.colDilation M i) ^ 2).mulVec v) ≤
      Statements.vecNormSq (fun r => M r i) * Statements.vecNormSq v := by
  set c : Fin N → ℝ := fun r => M r i
  set x : Fin N → ℝ := fun r => v (Sum.inl r)
  set y : Fin N → ℝ := fun r => v (Sum.inr r)
  have hnormSq : Statements.vecNormSq v =
      (∑ r : Fin N, (x r) ^ 2) + (∑ r : Fin N, (y r) ^ 2) := by
    simp [Statements.vecNormSq, Fintype.sum_sum_type, x, y]
  have hquad : dotProduct v (((Statements.colDilation M i) ^ 2).mulVec v) =
      (dotProduct x c) ^ 2 + Statements.vecNormSq c * (y i) ^ 2 := by
    rw [colDilation_sq]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      Matrix.mul_apply, Matrix.transpose_apply, Statements.colMatrix,
      Statements.vecNormSq, x, y, c]
    congr 1
    · have hleft : ∑ a : Fin N, v (Sum.inl a) *
          ∑ b : Fin N, (∑ k : Fin N, (if k = i then M a i else 0) * (if k = i then M b i else 0)) *
            v (Sum.inl b) =
          (∑ a : Fin N, v (Sum.inl a) * M a i) * (∑ b : Fin N, v (Sum.inl b) * M b i) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [hleft, sq]
    · have hright : ∑ a : Fin N, v (Sum.inr a) *
          ∑ b : Fin N, (∑ k : Fin N, (if a = i then M k i else 0) * (if b = i then M k i else 0)) *
            v (Sum.inr b) =
          (∑ k : Fin N, M k i ^ 2) * v (Sum.inr i) ^ 2 := by
        have hite : ∀ a : Fin N,
            v (Sum.inr a) *
              ∑ b : Fin N, (∑ k : Fin N, (if a = i then M k i else 0) * (if b = i then M k i else 0)) *
                v (Sum.inr b) =
            if a = i then (∑ k : Fin N, M k i ^ 2) * v (Sum.inr i) ^ 2 else 0 := by
          intro a
          by_cases ha : a = i
          · subst ha
            simp only [ite_true]
            have hinner : ∀ b : Fin N,
                (∑ k : Fin N, M k a * (if b = a then M k a else 0)) * v (Sum.inr b) =
                if b = a then (∑ k : Fin N, M k a ^ 2) * v (Sum.inr a) else 0 := by
              intro b
              by_cases hb : b = a
              · subst hb
                simp only [ite_true]
                congr 1
                apply Finset.sum_congr rfl
                intro k _; ring
              · simp [hb]
            simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            ring
          · simp [ha]
        simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hright
  rw [hquad, hnormSq]
  have hCS := Routine.MatrixAlgebra.cauchy_schwarz_dot x c
  have hyi : (y i) ^ 2 ≤ ∑ r : Fin N, (y r) ^ 2 :=
    Finset.single_le_sum (f := fun r => (y r) ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ i)
  have hc0 : 0 ≤ Statements.vecNormSq c := Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hCS' : (dotProduct x c) ^ 2 ≤ (∑ r : Fin N, (x r) ^ 2) * Statements.vecNormSq c := hCS
  nlinarith

/-- General Loewner domination for all `m ≥ 1` (Appendix D, eq. (760)):
`H_i^m ⪯ ‖c_i‖₂^m • I`. -/
theorem colDilation_pow_loewner {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    (m : ℕ) (hm : 1 ≤ m) (v : Fin N ⊕ Fin N → ℝ) :
    dotProduct v (((Statements.colDilation M i) ^ m).mulVec v) ≤
      (Statements.vecNorm (fun r => M r i)) ^ m * Statements.vecNormSq v := by
  set c : Fin N → ℝ := fun r => M r i
  have hcSq : (Statements.vecNorm c) ^ 2 = Statements.vecNormSq c :=
    Real.sq_sqrt (Finset.sum_nonneg (fun r _ => sq_nonneg _))
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 =>
      simpa only [pow_one] using colDilation_loewner_one M i v
    | 2 =>
      rw [hcSq]
      exact colDilation_loewner_two M i v
    | k + 3 =>
      have hpow : (Statements.colDilation M i) ^ (k + 3) =
          (Statements.colDilation M i) ^ k * (Statements.colDilation M i) ^ 3 := by
        rw [← pow_add]
      rw [hpow, colDilation_cube, Matrix.mul_smul, ← pow_succ,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hih := ih (k + 1) (by omega) (by omega)
      have hc0 : 0 ≤ Statements.vecNormSq c := Finset.sum_nonneg (fun r _ => sq_nonneg _)
      calc
        Statements.vecNormSq c * dotProduct v (((Statements.colDilation M i) ^ (k + 1)).mulVec v)
            ≤ Statements.vecNormSq c * ((Statements.vecNorm c) ^ (k + 1) * Statements.vecNormSq v) :=
              mul_le_mul_of_nonneg_left hih hc0
        _ = (Statements.vecNorm c) ^ (k + 3) * Statements.vecNormSq v := by
              rw [← hcSq]; ring

/-- Quadratic form of the Hermitian dilation equals `2 * x ⬝ᵥ (M *ᵥ y)`. -/
theorem hermitianDilation_quad {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N ⊕ Fin N → ℝ) :
    dotProduct v ((Statements.hermitianDilation M).mulVec v) =
      2 * dotProduct (fun r => v (Sum.inl r)) (M.mulVec (fun c => v (Sum.inr c))) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Statements.hermitianDilation, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.transpose_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have hswap : ∑ a : Fin N, v (Sum.inr a) * ∑ b : Fin N, M b a * v (Sum.inl b) =
      ∑ b : Fin N, v (Sum.inl b) * ∑ a : Fin N, M b a * v (Sum.inr a) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _; ring
  rw [hswap]
  ring

/-- Frobenius upper bound on bilinear forms `u ⬝ᵥ M *ᵥ w` for unit vectors. -/
theorem bilinear_bddAbove {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    BddAbove { r : ℝ | ∃ u w : Fin N → ℝ,
      Statements.vecNormSq u = 1 ∧ Statements.vecNormSq w = 1 ∧ r = dotProduct u (M.mulVec w) } := by
  refine ⟨∑ i : Fin N, ∑ j : Fin N, |M i j|, ?_⟩
  rintro r ⟨u, w, hu, hw, rfl⟩
  have hu1 : ∀ i, |u i| ≤ 1 := by
    intro i
    have hle : (u i) ^ 2 ≤ 1 := by
      rw [← hu]
      exact Finset.single_le_sum (f := fun k => (u k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_abs (u i), abs_nonneg (u i)]
  have hw1 : ∀ j, |w j| ≤ 1 := by
    intro j
    have hle : (w j) ^ 2 ≤ 1 := by
      rw [← hw]
      exact Finset.single_le_sum (f := fun k => (w k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_abs (w j), abs_nonneg (w j)]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have habs : u i * (M i j * w j) ≤ |u i| * (|M i j| * |w j|) := by
    rw [← abs_mul, ← abs_mul]; exact le_abs_self _
  have h1 : |u i| * (|M i j| * |w j|) ≤ 1 * (|M i j| * 1) := by
    apply mul_le_mul (hu1 i)
    · exact mul_le_mul_of_nonneg_left (hw1 j) (abs_nonneg _)
    · positivity
    · norm_num
  linarith

/-- Nonnegativity of `sigmaMax M` for `N ≥ 1`. -/
theorem sigmaMax_nonneg {N : ℕ} (hN : 1 ≤ N) (M : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ Statements.sigmaMax M := by
  let e0 : Fin N → ℝ := fun k => if k = ⟨0, by omega⟩ then 1 else 0
  have he0 : Statements.vecNormSq e0 = 1 := by
    simp [Statements.vecNormSq, e0]
  have hbdd := bilinear_bddAbove M
  by_cases hpos : 0 ≤ dotProduct e0 (M.mulVec e0)
  · exact le_trans hpos (le_csSup hbdd ⟨e0, e0, he0, he0, rfl⟩)
  · have hneg : 0 ≤ dotProduct (-e0) (M.mulVec e0) := by
      simp only [neg_dotProduct]; linarith
    have hne0 : Statements.vecNormSq (-e0) = 1 := by
      simp [Statements.vecNormSq, e0]
    exact le_trans hneg (le_csSup hbdd ⟨-e0, e0, hne0, he0, rfl⟩)

/-- Spectral preservation of Hermitian dilation (Appendix D, eq. (732)):
`λ_max(H(M)) = σ_max(M)` for `N ≥ 1`. -/
theorem lambdaMax_hermitianDilation_eq_sigmaMax {N : ℕ} (hN : 1 ≤ N)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    Statements.lambdaMax (Statements.hermitianDilation M) = Statements.sigmaMax M := by
  let S_lam := { r : ℝ | ∃ v : Fin N ⊕ Fin N → ℝ,
      Statements.vecNormSq v = 1 ∧ r = dotProduct v ((Statements.hermitianDilation M).mulVec v) }
  let S_sig := { r : ℝ | ∃ u w : Fin N → ℝ,
      Statements.vecNormSq u = 1 ∧ Statements.vecNormSq w = 1 ∧ r = dotProduct u (M.mulVec w) }
  have hbdd_sig : BddAbove S_sig := bilinear_bddAbove M
  have hne_sig : S_sig.Nonempty := by
    let e0 : Fin N → ℝ := fun k => if k = ⟨0, by omega⟩ then 1 else 0
    have he0 : Statements.vecNormSq e0 = 1 := by simp [Statements.vecNormSq, e0]
    exact ⟨dotProduct e0 (M.mulVec e0), e0, e0, he0, he0, rfl⟩
  have hne_lam : S_lam.Nonempty := by
    let e0 : Fin N ⊕ Fin N → ℝ := fun k => if k = Sum.inl ⟨0, by omega⟩ then 1 else 0
    have he0 : Statements.vecNormSq e0 = 1 := by simp [Statements.vecNormSq, e0]
    exact ⟨dotProduct e0 ((Statements.hermitianDilation M).mulVec e0), e0, he0, rfl⟩
  have hle_lam : ∀ r ∈ S_lam, r ≤ Statements.sigmaMax M := by
    rintro r ⟨v, hv, rfl⟩
    rw [hermitianDilation_quad]
    set x : Fin N → ℝ := fun k => v (Sum.inl k)
    set y : Fin N → ℝ := fun k => v (Sum.inr k)
    have hxy : Statements.vecNormSq x + Statements.vecNormSq y = 1 := by
      simpa [Statements.vecNormSq, Fintype.sum_sum_type, x, y] using hv
    have hx0 : 0 ≤ Statements.vecNormSq x := Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hy0 : 0 ≤ Statements.vecNormSq y := Finset.sum_nonneg (fun k _ => sq_nonneg _)
    by_cases hxz : Statements.vecNormSq x = 0
    · have hxzero : ∀ k, x k = 0 := by
        intro k
        have hle : (x k) ^ 2 ≤ 0 := by
          rw [← hxz]
          exact Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      have h0 : 2 * dotProduct x (M.mulVec y) = 0 := by simp [dotProduct, hxzero]
      rw [h0]
      exact sigmaMax_nonneg hN M
    · by_cases hyz : Statements.vecNormSq y = 0
      · have hyzero : ∀ k, y k = 0 := by
          intro k
          have hle : (y k) ^ 2 ≤ 0 := by
            rw [← hyz]
            exact Finset.single_le_sum (f := fun j => (y j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        have h0 : 2 * dotProduct x (M.mulVec y) = 0 := by
          simp [dotProduct, Matrix.mulVec, hyzero]
        rw [h0]
        exact sigmaMax_nonneg hN M
      · have hnx : 0 < Statements.vecNorm x :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne hx0 (Ne.symm hxz))
        have hny : 0 < Statements.vecNorm y :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne hy0 (Ne.symm hyz))
        set u : Fin N → ℝ := fun k => x k / Statements.vecNorm x
        set w : Fin N → ℝ := fun k => y k / Statements.vecNorm y
        have hu1 : Statements.vecNormSq u = 1 := by
          have hsq : (Statements.vecNorm x) ^ 2 = Statements.vecNormSq x := Real.sq_sqrt hx0
          simp only [Statements.vecNormSq, u, div_pow, ← Finset.sum_div]
          change Statements.vecNormSq x / (Statements.vecNorm x) ^ 2 = 1
          rw [hsq]
          exact div_self hxz
        have hw1 : Statements.vecNormSq w = 1 := by
          have hsq : (Statements.vecNorm y) ^ 2 = Statements.vecNormSq y := Real.sq_sqrt hy0
          simp only [Statements.vecNormSq, w, div_pow, ← Finset.sum_div]
          change Statements.vecNormSq y / (Statements.vecNorm y) ^ 2 = 1
          rw [hsq]
          exact div_self hyz
        have hscale : dotProduct x (M.mulVec y) =
            Statements.vecNorm x * Statements.vecNorm y * dotProduct u (M.mulVec w) := by
          have hx' : x = Statements.vecNorm x • u := by
            ext k; simp [u, mul_div_cancel₀ _ (ne_of_gt hnx)]
          have hy' : y = Statements.vecNorm y • w := by
            ext k; simp [w, mul_div_cancel₀ _ (ne_of_gt hny)]
          conv_lhs => rw [hx', hy']
          simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          ring
        have hmem : dotProduct u (M.mulVec w) ≤ Statements.sigmaMax M :=
          le_csSup hbdd_sig ⟨u, w, hu1, hw1, rfl⟩
        have hAMGM : 2 * Statements.vecNorm x * Statements.vecNorm y ≤ 1 := by
          have hsq : 0 ≤ (Statements.vecNorm x - Statements.vecNorm y) ^ 2 := sq_nonneg _
          have hsx : (Statements.vecNorm x) ^ 2 = Statements.vecNormSq x := Real.sq_sqrt hx0
          have hsy : (Statements.vecNorm y) ^ 2 = Statements.vecNormSq y := Real.sq_sqrt hy0
          nlinarith
        have hsig0 : 0 ≤ Statements.sigmaMax M := sigmaMax_nonneg hN M
        rw [hscale]
        have hprod0 : 0 ≤ 2 * Statements.vecNorm x * Statements.vecNorm y := by positivity
        calc
          2 * (Statements.vecNorm x * Statements.vecNorm y * dotProduct u (M.mulVec w))
              = (2 * Statements.vecNorm x * Statements.vecNorm y) * dotProduct u (M.mulVec w) := by ring
          _ ≤ (2 * Statements.vecNorm x * Statements.vecNorm y) * Statements.sigmaMax M :=
                mul_le_mul_of_nonneg_left hmem hprod0
          _ ≤ 1 * Statements.sigmaMax M := mul_le_mul_of_nonneg_right hAMGM hsig0
          _ = Statements.sigmaMax M := one_mul _
  have hbdd_lam : BddAbove S_lam := ⟨Statements.sigmaMax M, hle_lam⟩
  apply le_antisymm
  · exact csSup_le hne_lam hle_lam
  · apply csSup_le hne_sig
    rintro r ⟨u, w, hu, hw, rfl⟩
    let v : Fin N ⊕ Fin N → ℝ := Sum.elim (fun k => u k / Real.sqrt 2) (fun k => w k / Real.sqrt 2)
    have hv1 : Statements.vecNormSq v = 1 := by
      simp only [Statements.vecNormSq, Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr,
        div_pow, ← Finset.sum_div, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      change Statements.vecNormSq u / 2 + Statements.vecNormSq w / 2 = 1
      rw [hu, hw]; norm_num
    have hval : dotProduct v ((Statements.hermitianDilation M).mulVec v) = dotProduct u (M.mulVec w) := by
      rw [hermitianDilation_quad]
      simp only [v, Sum.elim_inl, Sum.elim_inr]
      have hsc : dotProduct (fun r => u r / Real.sqrt 2) (M.mulVec (fun c => w c / Real.sqrt 2)) =
          (1 / 2) * dotProduct u (M.mulVec w) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro c _
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
        rw [h2]
        ring
      rw [hsc]; ring
    exact le_csSup hbdd_lam ⟨v, hv1, hval.symm⟩

/-- Proof of Lemma 2 (`lem:sv_bound`, repaired with explicit independence and Gaussian-regime
constraint), conditional on Tropp's sub-exponential matrix Bernstein inequality and
composing with Lemma 1 (`Statements.LemMomentBound.Statement`). -/
theorem lem_sv_bound
    (hMoment : Statements.LemMomentBound.Statement)
    (hBernstein : Statements.MatrixBernstein.TroppSubExpBernstein) :
    Statements.LemSvBound.Statement := by
  intro Ω _ N μ _ ΔB lamMax lamMaxAll δ hHyp
  rcases hHyp with ⟨hN, hδpos, hδle, hLamAllPos, hLamLe, hLamSumPos,
    hCols, hIndep, hZeroMean, hIntPow, hRegime⟩
  set lamSum : ℝ := ∑ i : Fin N, lamMax i
  set R : ℝ := Real.sqrt (lamMaxAll * (((N : ℝ) + 2) / 4))
  set aSq : Fin N → ℝ := fun i => Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) * lamMax i
  set ξ : ℝ := Statements.svRadius N δ lamSum
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have haSqNonneg : ∀ i, 0 ≤ aSq i := by
    intro i
    have hli : 0 ≤ lamMax i := (hCols i).1
    exact mul_nonneg (Real.sqrt_nonneg _) hli
  have haSqSum : ∑ i : Fin N, aSq i = Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) * lamSum := by
    simp only [aSq, ← Finset.mul_sum, lamSum]
  have haSqSumPos : 0 < ∑ i : Fin N, aSq i := by
    rw [haSqSum]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hLamSumPos
  -- Verify Loewner moment condition for Tropp's matrix Bernstein using Lemma 1 + `H_i^m ⪯ ‖c_i‖^m I`
  have hLoewnerMom : ∀ (i : Fin N) (m : ℕ), 2 ≤ m →
      Statements.loewnerLe
        (Statements.matExp μ (fun ω => (Statements.colDilation (ΔB ω) i) ^ m))
        (((Nat.factorial m : ℝ) / 2 * R ^ (m - 2) * aSq i) •
          (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) := by
    intro i m hm v
    -- Compute `v ⬝ᵥ (matExp μ (H_i^m) *ᵥ v) = ∫ ω, v ⬝ᵥ (H_i(ω)^m *ᵥ v) ∂μ`
    have hQuadInt : dotProduct v
        ((Statements.matExp μ (fun ω => (Statements.colDilation (ΔB ω) i) ^ m)).mulVec v) =
        ∫ ω, dotProduct v (((Statements.colDilation (ΔB ω) i) ^ m).mulVec v) ∂μ := by
      simp only [dotProduct, Matrix.mulVec, Statements.matExp, Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro r _
        rw [MeasureTheory.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro c _
          have h1 : ∀ ω, v r * (((Statements.colDilation (ΔB ω) i) ^ m) r c * v c) =
              (v r * v c) * ((Statements.colDilation (ΔB ω) i) ^ m) r c := fun ω => by ring
          simp_rw [h1]
          rw [MeasureTheory.integral_const_mul]
          ring
        · intro c _
          have h1 : (fun ω => v r * (((Statements.colDilation (ΔB ω) i) ^ m) r c * v c)) =
              fun ω => (v r * v c) * ((Statements.colDilation (ΔB ω) i) ^ m) r c := by
            ext ω; ring
          rw [h1]
          exact (hIntPow i m r c hm).const_mul (v r * v c)
      · intro r _
        apply MeasureTheory.integrable_finsetSum
        intro c _
        have h1 : (fun ω => v r * (((Statements.colDilation (ΔB ω) i) ^ m) r c * v c)) =
            fun ω => (v r * v c) * ((Statements.colDilation (ΔB ω) i) ^ m) r c := by
          ext ω; ring
        rw [h1]
        exact (hIntPow i m r c hm).const_mul (v r * v c)
    have hIntLHS : MeasureTheory.Integrable
        (fun ω => dotProduct v (((Statements.colDilation (ΔB ω) i) ^ m).mulVec v)) μ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply MeasureTheory.integrable_finsetSum
      intro r _
      apply MeasureTheory.integrable_finsetSum
      intro c _
      have h1 : (fun ω => v r * (((Statements.colDilation (ΔB ω) i) ^ m) r c * v c)) =
          fun ω => (v r * v c) * ((Statements.colDilation (ΔB ω) i) ^ m) r c := by
        ext ω; ring
      rw [h1]
      exact (hIntPow i m r c hm).const_mul (v r * v c)
    have hIntNorm : MeasureTheory.Integrable
        (fun ω => (Statements.vecNorm (fun r => ΔB ω r i)) ^ m) μ := by
      rcases hCols i with ⟨_, _, _, _, _, _, _, hM⟩
      exact (hM m hm).1
    have hStep1 : ∫ ω, dotProduct v (((Statements.colDilation (ΔB ω) i) ^ m).mulVec v) ∂μ ≤
        (∫ ω, (Statements.vecNorm (fun r => ΔB ω r i)) ^ m ∂μ) * Statements.vecNormSq v := by
      rw [← MeasureTheory.integral_mul_const]
      exact MeasureTheory.integral_mono hIntLHS (hIntNorm.mul_const (Statements.vecNormSq v))
        (fun ω => colDilation_pow_loewner (ΔB ω) i m (by omega) v)
    have hLem1 := hMoment N m μ (fun ω r => ΔB ω r i) (lamMax i) hN hm (hCols i)
    -- Algebraic match: Lemma 1 RHS ≤ `(m!/2) * R^(m-2) * aSq i`
    have hAlg : (Nat.factorial m : ℝ) * Real.sqrt (4 * (N : ℝ) / ((N : ℝ) + 2)) *
        (lamMax i * (((N : ℝ) + 2) / 4)) ^ ((m : ℝ) / 2) ≤
        (Nat.factorial m : ℝ) / 2 * R ^ (m - 2) * aSq i := by
      have hli0 : 0 ≤ lamMax i := (hCols i).1
      have hbase_le : lamMax i * (((N : ℝ) + 2) / 4) ≤ R ^ 2 := by
        have hRsq : R ^ 2 = lamMaxAll * (((N : ℝ) + 2) / 4) := Real.sq_sqrt (by positivity)
        rw [hRsq]
        exact mul_le_mul_of_nonneg_right (hLamLe i) (by positivity)
      have hbase0 : 0 ≤ lamMax i * (((N : ℝ) + 2) / 4) := by positivity
      have hpow_split : (lamMax i * (((N : ℝ) + 2) / 4)) ^ ((m : ℝ) / 2) =
          (lamMax i * (((N : ℝ) + 2) / 4)) ^ (((m - 2 : ℕ) : ℝ) / 2) *
            (lamMax i * (((N : ℝ) + 2) / 4)) := by
        have hm2 : ((m : ℝ) / 2) = (((m - 2 : ℕ) : ℝ) / 2) + 1 := by
          have : (m : ℝ) = ((m - 2 : ℕ) : ℝ) + 2 := by
            exact_mod_cast (Nat.sub_add_cancel hm).symm
          linarith
        by_cases hz : lamMax i * (((N : ℝ) + 2) / 4) = 0
        · rw [hz, Real.zero_rpow (by positivity), mul_zero]
        · rw [hm2, Real.rpow_add (lt_of_le_of_ne hbase0 (Ne.symm hz)), Real.rpow_one]
      have hrpow_le : (lamMax i * (((N : ℝ) + 2) / 4)) ^ (((m - 2 : ℕ) : ℝ) / 2) ≤ R ^ (m - 2) := by
        have hRpow : (R ^ 2) ^ (((m - 2 : ℕ) : ℝ) / 2) = R ^ (m - 2) := by
          rw [← Real.rpow_natCast R 2, ← Real.rpow_mul (le_of_lt hRpos)]
          have h2 : (2 : ℕ) * (((m - 2 : ℕ) : ℝ) / 2) = ((m - 2 : ℕ) : ℝ) := by
            push_cast; ring
          rw [h2, Real.rpow_natCast]
        rw [← hRpow]
        exact Real.rpow_le_rpow hbase0 hbase_le (by positivity)
      have hsqrt_id : Real.sqrt (4 * (N : ℝ) / ((N : ℝ) + 2)) * (((N : ℝ) + 2) / 4) =
          Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) / 2 := by
        have hsqL : (Real.sqrt (4 * (N : ℝ) / ((N : ℝ) + 2)) * (((N : ℝ) + 2) / 4)) ^ 2 =
            (Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) / 2) ^ 2 := by
          rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hN2pos]
          ring
        have hL0 : 0 ≤ Real.sqrt (4 * (N : ℝ) / ((N : ℝ) + 2)) * (((N : ℝ) + 2) / 4) := by positivity
        have hR0 : 0 ≤ Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) / 2 := by positivity
        nlinarith
      rw [hpow_split]
      calc
        (Nat.factorial m : ℝ) * Real.sqrt (4 * (N : ℝ) / ((N : ℝ) + 2)) *
            ((lamMax i * (((N : ℝ) + 2) / 4)) ^ (((m - 2 : ℕ) : ℝ) / 2) *
              (lamMax i * (((N : ℝ) + 2) / 4)))
            = (Nat.factorial m : ℝ) *
                (Real.sqrt (4 * (N : ℝ) / ((N : ℝ) + 2)) * (((N : ℝ) + 2) / 4)) *
                lamMax i * (lamMax i * (((N : ℝ) + 2) / 4)) ^ (((m - 2 : ℕ) : ℝ) / 2) := by ring
        _ = (Nat.factorial m : ℝ) / 2 * aSq i *
              (lamMax i * (((N : ℝ) + 2) / 4)) ^ (((m - 2 : ℕ) : ℝ) / 2) := by
              rw [hsqrt_id]; simp only [aSq]; ring
        _ ≤ (Nat.factorial m : ℝ) / 2 * aSq i * R ^ (m - 2) :=
              mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = (Nat.factorial m : ℝ) / 2 * R ^ (m - 2) * aSq i := by ring
    have hvSq0 : 0 ≤ Statements.vecNormSq v := Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hRHS_id : dotProduct v
        ((((Nat.factorial m : ℝ) / 2 * R ^ (m - 2) * aSq i) •
          (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)).mulVec v) =
        ((Nat.factorial m : ℝ) / 2 * R ^ (m - 2) * aSq i) * Statements.vecNormSq v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      simp [Statements.vecNormSq, dotProduct, sq]
    rw [hQuadInt, hRHS_id]
    exact le_trans hStep1 (mul_le_mul_of_nonneg_right (le_trans hLem1 hAlg) hvSq0)
  -- Verify regime condition `ξ ≤ (∑ aSq) / R`
  have hRatio : (∑ i : Fin N, aSq i) / R =
      Real.sqrt (4 * (N : ℝ) / lamMaxAll) * lamSum := by
    rw [haSqSum]
    have hsq : (Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) / R) ^ 2 =
        (Real.sqrt (4 * (N : ℝ) / lamMaxAll)) ^ 2 := by
      have hRsq : R ^ 2 = lamMaxAll * (((N : ℝ) + 2) / 4) := Real.sq_sqrt (by positivity)
      rw [div_pow, Real.sq_sqrt (by positivity), hRsq, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hN2pos, ne_of_gt hLamAllPos]
    have hL0 : 0 ≤ Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) / R := by positivity
    have hR0 : 0 ≤ Real.sqrt (4 * (N : ℝ) / lamMaxAll) := Real.sqrt_nonneg _
    have hcoeff : Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) / R = Real.sqrt (4 * (N : ℝ) / lamMaxAll) := by
      nlinarith
    rw [mul_div_right_comm, hcoeff]
  have hξnonneg : 0 ≤ ξ := by
    unfold ξ Statements.svRadius
    positivity
  have hξle : ξ ≤ (∑ i : Fin N, aSq i) / R := by
    rw [hRatio]
    exact hRegime
  -- Apply Tropp's matrix Bernstein inequality
  have hTail := hBernstein N μ (fun i ω => Statements.colDilation (ΔB ω) i) R aSq ξ
    hN hRpos haSqNonneg haSqSumPos
    (fun i ω => colDilation_transpose (ΔB ω) i)
    hIndep hZeroMean hLoewnerMom hξnonneg hξle
  -- Simplify event `{ ξ ≤ σ_max(ΔB) } = { ξ ≤ λ_max(∑ H_i) }`
  have hEventEq : { ω | ξ ≤ Statements.sigmaMax (ΔB ω) } =
      { ω | ξ ≤ Statements.lambdaMax (∑ i : Fin N, Statements.colDilation (ΔB ω) i) } := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← hermitianDilation_eq_sum_colDilation (ΔB ω),
        lambdaMax_hermitianDilation_eq_sigmaMax hN (ΔB ω)]
  -- Simplify tail probability `2N * exp(-ξ² / (4 ∑ aSq)) = δ`
  have hTailEq : (2 * (N : ℝ)) * Real.exp (-(ξ ^ 2) / (4 * (∑ i : Fin N, aSq i))) = δ := by
    have hlogNonneg : 0 ≤ Real.log (2 * (N : ℝ) / δ) :=
      Real.log_nonneg ((one_le_div hδpos).mpr hδle)
    have hξsq : ξ ^ 2 = 4 * Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) *
        (Real.log (2 * (N : ℝ) / δ) * lamSum) := by
      dsimp only [ξ, Statements.svRadius]
      have hrpow_sq : (((N : ℝ) ^ 2 + 2 * (N : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 =
          Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) := by
        have hpos : 0 ≤ (N : ℝ) ^ 2 + 2 * (N : ℝ) := by positivity
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos]
        have hhalf : ((1 : ℝ) / 4) * (2 : ℕ) = (1 : ℝ) / 2 := by push_cast; ring
        rw [hhalf, ← Real.sqrt_eq_rpow]
        congr 1; ring
      rw [mul_pow, mul_pow, hrpow_sq, Real.sq_sqrt (mul_nonneg hlogNonneg (le_of_lt hLamSumPos))]
      ring
    rw [hξsq, haSqSum]
    have hdenNe : 4 * (Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) * lamSum) ≠ 0 := by
      have := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 2))
      positivity
    have hfrac : -(4 * Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) *
        (Real.log (2 * (N : ℝ) / δ) * lamSum)) /
        (4 * (Real.sqrt ((N : ℝ) * ((N : ℝ) + 2)) * lamSum)) =
        -Real.log (2 * (N : ℝ) / δ) := by
      field_simp [hdenNe]
    rw [hfrac, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδpos)]
    field_simp [ne_of_gt hNpos, ne_of_gt hδpos]
  rw [hEventEq]
  rwa [hTailEq] at hTail

/-- Audit counterexample showing that the manuscript's dropped Gaussian-regime constraint
(Appendix D, eq. (775)) fails for `N = 1`, `δ = 1/2`, and any `lam > 0`:
`svRadius 1 (1/2) lam > √(4 * 1 / lam) * lam`. -/
theorem regime_constraint_fails_N_eq_one (lam : ℝ) (hlam : 0 < lam) :
    Real.sqrt (4 * (1 : ℝ) / lam) * lam < Statements.svRadius 1 (1 / 2) lam := by
  have h1 : 0 ≤ Real.sqrt (4 * (1 : ℝ) / lam) * lam := by positivity
  have h2 : 0 ≤ Statements.svRadius 1 (1 / 2) lam := by
    unfold Statements.svRadius; positivity
  suffices hsq : (Real.sqrt (4 * (1 : ℝ) / lam) * lam) ^ 2 <
      (Statements.svRadius 1 (1 / 2) lam) ^ 2 by
    nlinarith
  have hL : (Real.sqrt (4 * (1 : ℝ) / lam) * lam) ^ 2 = 4 * lam := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hlam]
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    have hthird : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 3 : ℝ))
      linarith
    have hexp_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
      rw [Real.exp_neg] at hthird
      have hmul : (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤ (Real.exp (1 / 3 : ℝ))⁻¹ * Real.exp (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hthird (le_of_lt hpos)
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
      linarith
    have hexp1 : Real.exp 1 < 4 := by
      have hcube : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hcube]
      have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_third 3
      linarith [show (3 / 2 : ℝ) ^ 3 < 4 by norm_num]
    have := Real.log_lt_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at this
  have hR : (Statements.svRadius 1 (1 / 2) lam) ^ 2 =
      4 * Real.sqrt 3 * (Real.log 4 * lam) := by
    unfold Statements.svRadius
    have hdiv : 2 * ((1 : ℕ) : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
    have h3 : ((1 : ℕ) : ℝ) ^ 2 + 2 * ((1 : ℕ) : ℝ) = 3 := by norm_num
    rw [hdiv, h3]
    have hrpow_sq : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have hhalf : ((1 : ℝ) / 4) * (2 : ℕ) = (1 : ℝ) / 2 := by push_cast; ring
      rw [hhalf, ← Real.sqrt_eq_rpow]
    rw [mul_pow, mul_pow, hrpow_sq, Real.sq_sqrt (by nlinarith)]
    ring
  rw [hL, hR]
  have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hprod : (1 : ℝ) < Real.sqrt 3 * Real.log 4 := by nlinarith
  nlinarith

end LemSvBound
end Proofs
