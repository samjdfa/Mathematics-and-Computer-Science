import Saf.DualityOddPathGraph

open scoped BigOperators

namespace Saf.DualityTests

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

def pathLeftSpin {k : ℕ} (x : Q) (u : Fin k → Q) (i : Fin (k+1)) : Q :=
  if hi : i.val=0 then x else u ⟨i.val-1,by have := i.isLt; omega⟩

def pathRightSpin {k : ℕ} (y : Q) (v : Fin k → Q) (i : Fin (k+1)) : Q :=
  if hi : i.val<k then v ⟨i.val,hi⟩ else y

noncomputable def oddPathWeight (M : Matrix Q Q ℝ) (k : ℕ) (x y : Q)
    (u v : Fin k → Q) : ℝ :=
  (∏ i : Fin (k+1), M (pathLeftSpin x u i) (pathRightSpin y v i))*
    (∏ j : Fin k, M (u j) (v j))

noncomputable def oddKernel (M : Matrix Q Q ℝ) (k : ℕ) : Matrix Q Q ℝ :=
  fun x y => ∑ p : (Fin k → Q) × (Fin k → Q), oddPathWeight M k x y p.1 p.2

private theorem pathLeft_snoc_castSucc {k : ℕ} (x a : Q) (u : Fin k → Q) (i : Fin (k+1)) :
    pathLeftSpin x (Fin.lastCases a u) i.castSucc=pathLeftSpin x u i := by
  by_cases hi : i.val=0
  · simp [pathLeftSpin,hi]
  · have hJ : i.val-1<k := by have := i.isLt; omega
    let j : Fin k := ⟨i.val-1,hJ⟩
    change (if h : i.val=0 then x else Fin.lastCases a u ⟨i.val-1,_⟩)=
      (if h : i.val=0 then x else u ⟨i.val-1,_⟩)
    rw [dif_neg hi,dif_neg hi]
    exact Fin.lastCases_castSucc _ _ j

private theorem pathRight_snoc_castSucc {k : ℕ} (y b : Q) (v : Fin k → Q) (i : Fin (k+1)) :
    pathRightSpin y (Fin.lastCases b v) i.castSucc=pathRightSpin b v i := by
  have hI := i.isLt
  by_cases hi : i.val<k
  · rw [pathRightSpin,dif_pos (show i.castSucc.val<k+1 from hI),pathRightSpin,dif_pos hi]
    exact Fin.lastCases_castSucc _ _ (⟨i.val,hi⟩ : Fin k)
  · have hej : i=Fin.last k := Fin.ext (by simp; omega)
    subst i
    simp [pathRightSpin]

private theorem pathLeft_snoc_last {k : ℕ} (x a : Q) (u : Fin k → Q) :
    pathLeftSpin x (Fin.lastCases a u) (Fin.last (k+1))=a := by
  simp [pathLeftSpin]

private theorem pathRight_snoc_last {k : ℕ} (y b : Q) (v : Fin k → Q) :
    pathRightSpin y (Fin.lastCases b v) (Fin.last (k+1))=y := by
  simp [pathRightSpin]

theorem oddPathWeight_snoc (M : Matrix Q Q ℝ) (k : ℕ) (x y a b : Q) (u v : Fin k → Q) :
    oddPathWeight M (k+1) x y (Fin.lastCases a u) (Fin.lastCases b v)=
      oddPathWeight M k x b u v*(M a b*M a y) := by
  unfold oddPathWeight
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
  simp only [pathLeft_snoc_castSucc,pathRight_snoc_castSucc,pathLeft_snoc_last,pathRight_snoc_last,
    Fin.lastCases_castSucc,Fin.lastCases_last]
  ring

private def snocPairEquiv (k : ℕ) :
    ((Q × Q) × ((Fin k → Q) × (Fin k → Q))) ≃
      ((Fin (k+1) → Q) × (Fin (k+1) → Q)) where
  toFun p := (Fin.lastCases p.1.1 p.2.1,Fin.lastCases p.1.2 p.2.2)
  invFun f := ((f.1 (Fin.last k),f.2 (Fin.last k)),(f.1 ∘ Fin.castSucc,f.2 ∘ Fin.castSucc))
  left_inv p := by
    apply Prod.ext <;> apply Prod.ext <;> first | simp | funext i; simp
  right_inv p := by
    apply Prod.ext <;> funext i <;> refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem oddKernel_zero (M : Matrix Q Q ℝ) : oddKernel M 0=M := by
  classical
  ext x y
  letI : Unique (Fin 0 → Q) :=
    ⟨⟨fun x => x.elim0⟩,fun f => funext (fun x => x.elim0)⟩
  simp [oddKernel,oddPathWeight,pathLeftSpin,pathRightSpin]

theorem oddKernel_succ (M : Matrix Q Q ℝ) (k : ℕ) :
    oddKernel M (k+1)=oddKernel M k*gram M := by
  classical
  ext x y
  unfold oddKernel
  rw [← Fintype.sum_equiv (snocPairEquiv k) _ _ (fun _ => rfl),Fintype.sum_prod_type]
  change (∑ a : Q, ∑ b : Q, ∑ uv : (Fin k → Q) × (Fin k → Q),
    oddPathWeight M (k+1) x y (Fin.lastCases a uv.1) (Fin.lastCases b uv.2))=_
  simp_rw [oddPathWeight_snoc,← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply,gram,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]

/-- Summing over each internal vertex of the alternating odd
path gives the actual matrix M(MᵀM)^k. -/
theorem oddKernel_eq (M : Matrix Q Q ℝ) (k : ℕ) : oddKernel M k=M*gram M^k := by
  induction k with
  | zero => simp [oddKernel_zero]
  | succ k ih => rw [oddKernel_succ,ih,pow_succ,mul_assoc]

end Saf.DualityTests
