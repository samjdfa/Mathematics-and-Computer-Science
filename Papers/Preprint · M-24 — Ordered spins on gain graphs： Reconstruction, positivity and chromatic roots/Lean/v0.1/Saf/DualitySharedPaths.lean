import Saf.DualityGram

open scoped BigOperators
open Polynomial Matrix

namespace Saf.DualityTests

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

def rowPermutation (e : Equiv.Perm Q) (M : Matrix Q Q ℝ) : Matrix Q Q ℝ :=
  fun i j => M (e i) j

theorem gram_rowPermutation (e : Equiv.Perm Q) (M : Matrix Q Q ℝ) :
    gram (rowPermutation e M)=gram M := by
  ext i j
  simp only [gram,Matrix.mul_apply,Matrix.transpose_apply,rowPermutation]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem rowPermutation_mul (e : Equiv.Perm Q) (M A : Matrix Q Q ℝ) :
    rowPermutation e (M*A)=rowPermutation e M*A := by
  ext i j
  simp only [rowPermutation,Matrix.mul_apply]

private theorem gram_power_move (M : Matrix Q Q ℝ) (k : ℕ) :
    gram M^k*M.transpose=M.transpose*gram M.transpose^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hStep : gram M*M.transpose=M.transpose*gram M.transpose := by
      simp only [gram,Matrix.transpose_transpose,mul_assoc]
    rw [pow_succ',mul_assoc,ih,← mul_assoc,hStep,mul_assoc,← pow_succ']

theorem transpose_odd_path (M : Matrix Q Q ℝ) (k : ℕ) :
    (M*gram M^k).transpose=M.transpose*gram M.transpose^k := by
  have hSym : (gram M).transpose=gram M := by simp [gram,Matrix.transpose_mul]
  rw [Matrix.transpose_mul,Matrix.transpose_pow,hSym,gram_power_move]

/-- Write the polynomial as its bounded coefficient list, then
expand matrix evaluation using the scalar action of coefficients. -/
theorem gram_path_expansion (M : Matrix Q Q ℝ) (p : ℝ[X]) (s : ℕ) (hs : p.natDegree≤s) :
    M*aeval (gram M) p =
      ∑ j : Fin (s+1), p.coeff j.val • (M*gram M^j.val) := by
  classical
  have hP : p=∑ j : Fin (s+1), C (p.coeff j.val)*X^j.val := by
    ext k
    rw [Polynomial.finset_sum_coeff]
    by_cases hk : k≤s
    · let i : Fin (s+1) := ⟨k,by omega⟩
      rw [Finset.sum_eq_single i]
      · simp [i,Polynomial.coeff_C_mul_X_pow]
      · intro j _ hj
        have hJ : j.val≠k := fun he => hj (Fin.ext he)
        simp [Polynomial.coeff_C_mul_X_pow,hJ,Ne.symm hJ]
      · simp
    · have hz : p.coeff k=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact hz.trans (Finset.sum_eq_zero (fun j _ => by
        have hJ := j.isLt
        have hn : j.val≠k := by omega
        simp [Polynomial.coeff_C_mul_X_pow,hn,Ne.symm hn])).symm
  conv_lhs => rw [hP]
  simp only [map_sum,Matrix.mul_sum,map_mul,map_pow,aeval_X,aeval_C,← Algebra.smul_def,
    Matrix.mul_smul]

/-- The same coefficient list realizes each row permutation of M
and each transpose of such a permutation. The coefficient at
zero is unused, so every retained path has length at least three. -/
theorem shared_odd_path_coefficients (M : Matrix Q Q ℝ) :
    ∃ c : Fin (Fintype.card Q+1) → ℝ, c 0=0 ∧
      ∀ e : Equiv.Perm Q,
        (∑ j, c j • (rowPermutation e M*gram (rowPermutation e M)^j.val))=rowPermutation e M ∧
        (∑ j, c j • ((rowPermutation e M).transpose*gram (rowPermutation e M).transpose^j.val))=
          (rowPermutation e M).transpose := by
  obtain ⟨p,h₀,hD,hM,_⟩ := path_polynomial_of_gram_charpoly M M rfl
  let c (j : Fin (Fintype.card Q+1)) := p.coeff j.val
  refine ⟨c,h₀,fun e => ?_⟩
  have hRow : (∑ j, c j • (rowPermutation e M*gram (rowPermutation e M)^j.val))=
      rowPermutation e M := by
    rw [← gram_path_expansion _ p _ hD,gram_rowPermutation,← rowPermutation_mul,hM]
  refine ⟨hRow,?_⟩
  have hTr := congrArg Matrix.transpose hRow
  simpa only [Matrix.transpose_sum,Matrix.transpose_smul,transpose_odd_path] using hTr

end Saf.DualityTests

namespace Saf

open DualityTests

variable {Q G : Type*} [Fintype Q] [DecidableEq Q] [PartialOrder Q] [DecidableLE Q] [Group G]

/-- One coefficient list works simultaneously for all gain
matrices in both orientations. -/
theorem reversal_shared_path_coefficients (A : RightAction G Q) (u : ℝ) :
    ∃ c : Fin (Fintype.card Q+1) → ℝ, c 0=0 ∧
      ∀ g : G,
        (∑ j, c j • ((forwardArcWeight A u g : Matrix Q Q ℝ)*
          gram (forwardArcWeight A u g)^j.val))=forwardArcWeight A u g ∧
        (∑ j, c j • ((reverseArcWeight A u g : Matrix Q Q ℝ)*
          gram (reverseArcWeight A u g)^j.val))=reverseArcWeight A u g := by
  let M : Matrix Q Q ℝ := fun x y => u^intervalSize x y
  obtain ⟨c,h₀,h⟩ := shared_odd_path_coefficients M
  exact ⟨c,h₀,fun g => ⟨(h (A.translate g)).1,(h (A.translate g⁻¹)).2⟩⟩

end Saf
