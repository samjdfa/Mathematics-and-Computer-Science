import Saf.DualityMultigraph
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Div

open scoped BigOperators
open Polynomial Matrix

namespace Saf.DualityTests

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

def gram (M : Matrix Q Q ℝ) : Matrix Q Q ℝ := M.transpose*M

private theorem dot_transpose (M : Matrix Q Q ℝ) (x y : Q → ℝ) :
    dotProduct x (M.transpose.mulVec y)=dotProduct (M.mulVec x) y := by
  simp only [dotProduct,Matrix.mulVec,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem gram_inner (M : Matrix Q Q ℝ) (x y : Q → ℝ) :
    dotProduct x ((gram M).mulVec y)=dotProduct (M.mulVec x) (M.mulVec y) := by
  rw [gram,← Matrix.mulVec_mulVec,dot_transpose]

private theorem dot_self_eq_zero {x : Q → ℝ} (h : dotProduct x x=0) : x=0 := by
  funext i
  have he : x i*x i≤dotProduct x x :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  rw [h] at he
  change x i=0
  nlinarith

private theorem gram_kernel (M : Matrix Q Q ℝ) (x : Q → ℝ) :
    (gram M).mulVec x=0 ↔ M.mulVec x=0 := by
  constructor
  · intro h
    apply dot_self_eq_zero
    rw [← gram_inner M x x,h]
    simp [dotProduct]
  · intro h
    rw [gram,← Matrix.mulVec_mulVec,h]
    simp [Matrix.mulVec,dotProduct]

private theorem gram_symmetry_inner (M : Matrix Q Q ℝ) (x y : Q → ℝ) :
    dotProduct x ((gram M).mulVec y)=dotProduct y ((gram M).mulVec x) := by
  rw [gram_inner,gram_inner]
  simp only [dotProduct,mul_comm]

/-- No power of a real Gram matrix acquires a new kernel. This
uses only the sum-of-squares identity and self-adjointness. -/
theorem gram_power_kernel (M : Matrix Q Q ℝ) (n : ℕ) (x : Q → ℝ)
    (h : ((gram M)^n).mulVec x=0) : M.mulVec x=0 := by
  induction n generalizing x with
  | zero =>
    have hx : x=0 := by simpa using h
    rw [hx]
    simp [Matrix.mulVec,dotProduct]
  | succ n ih =>
    let y := (gram M).mulVec x
    have hy : ((gram M)^n).mulVec y=0 := by
      rw [pow_succ,← Matrix.mulVec_mulVec] at h
      exact h
    have hy₀ : (gram M).mulVec y=0 := (gram_kernel M y).mpr (ih y hy)
    have hxy : dotProduct y y=0 := by
      change dotProduct y ((gram M).mulVec x)=0
      rw [gram_symmetry_inner M y x,hy₀]
      simp [dotProduct]
    exact (gram_kernel M x).mp (dot_self_eq_zero hxy)

private theorem gram_power_matrix_kernel (M A : Matrix Q Q ℝ) (n : ℕ)
    (h : (gram M)^n*A=0) : M*A=0 := by
  ext i j
  let x (k : Q) := A k j
  have hx : ((gram M)^n).mulVec x=0 := by
    funext k
    exact congrArg (fun B : Matrix Q Q ℝ => B k j) h
  exact congrFun (gram_power_kernel M n x hx) i

private theorem X_power_remove (P : ℝ[X]) (hP : P≠0) :
    ∃ (k : ℕ) (Q : ℝ[X]), P=X^k*Q ∧ Q.coeff 0≠0 ∧ Q.natDegree≤P.natDegree := by
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases h0 : P.coeff 0=0
    · have he : P=X*P.divX := by
        ext i
        cases i with
        | zero => simpa using h0
        | succ i => simp [Polynomial.coeff_X_mul,Polynomial.coeff_divX]
      have hd : P.divX≠0 := by
        intro hn
        exact hP (by rw [he,hn,mul_zero])
      have hdeg : P.divX.natDegree+1=P.natDegree := by
        conv_rhs => rw [he]
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hd,Polynomial.natDegree_X]
        omega
      obtain ⟨k,Q,hQ,hQ0,hQd⟩ := ih _ (by omega) _ hd rfl
      refine ⟨k+1,Q,?_ ,hQ0,by omega⟩
      calc
        _ = X*P.divX := he
        _ = X^(k+1)*Q := by rw [hQ,pow_succ]; ring
    · exact ⟨0,P,by simp,h0,le_rfl⟩

/-- A common nonzero annihilating polynomial for two Gram
matrices yields one polynomial vanishing at zero that acts
as the identity after multiplication by either original matrix.
Its degree is bounded by the degree of the annihilator. -/
theorem common_gram_path_polynomial (A B : Matrix Q Q ℝ) (P : ℝ[X])
    (hP : P≠0) (hA : aeval (gram A) P=0) (hB : aeval (gram B) P=0) :
    ∃ f : ℝ[X], f.coeff 0=0 ∧ f.natDegree≤P.natDegree ∧
      A*aeval (gram A) f=A ∧ B*aeval (gram B) f=B := by
  obtain ⟨k,Z,hZ,h₀,hDegree⟩ := X_power_remove P hP
  let f : ℝ[X] := 1-Z*C (Z.coeff 0)⁻¹
  have hf (M : Matrix Q Q ℝ) (h : aeval (gram M) P=0) :
      M*aeval (gram M) f=M := by
    rw [hZ,map_mul,map_pow,aeval_X] at h
    have hZ' := gram_power_matrix_kernel M (aeval (gram M) Z) k h
    unfold f
    rw [map_sub,map_one,map_mul,mul_sub,mul_one,← mul_assoc,hZ',zero_mul,sub_zero]
  have hd : f.natDegree≤P.natDegree := by
    have hMul := Polynomial.natDegree_mul_le (p := Z) (q := C (Z.coeff 0)⁻¹)
    have hAdd := Polynomial.natDegree_sub_le (1 : ℝ[X]) (Z*C (Z.coeff 0)⁻¹)
    simp only [Polynomial.natDegree_one,zero_le,max_eq_right,Polynomial.natDegree_C,add_zero] at hMul hAdd
    exact hAdd.trans (hMul.trans hDegree)
  exact ⟨f,by simp [f,Polynomial.coeff_mul,h₀],hd,hf A hA,hf B hB⟩

/-- Cayley–Hamilton supplies a common admissible path polynomial
once the two Gram matrices have the same characteristic polynomial. -/
theorem path_polynomial_of_gram_charpoly (A B : Matrix Q Q ℝ)
    (h : (gram A).charpoly=(gram B).charpoly) :
    ∃ f : ℝ[X], f.coeff 0=0 ∧ f.natDegree≤Fintype.card Q ∧
      A*aeval (gram A) f=A ∧ B*aeval (gram B) f=B := by
  classical
  let P := (gram A).charpoly
  have hP : P≠0 := (Matrix.charpoly_monic _).ne_zero
  have hA : aeval (gram A) P=0 := Matrix.aeval_self_charpoly (gram A)
  have hB : aeval (gram B) P=0 := h.symm ▸ Matrix.aeval_self_charpoly (gram B)
  obtain ⟨f,h₀,hd,hFA,hFB⟩ := common_gram_path_polynomial A B P hP hA hB
  exact ⟨f,h₀,hd.trans_eq (Matrix.natDegree_charpoly _),hFA,hFB⟩

end Saf.DualityTests
