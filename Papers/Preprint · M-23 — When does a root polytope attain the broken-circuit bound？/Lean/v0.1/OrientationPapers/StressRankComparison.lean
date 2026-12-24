import OrientationPapers.RelativePolynomial
import OrientationPapers.RelativeLink
import Mathlib

namespace Papers.StressChase

open Papers.RelativePolynomial Papers.EhrhartCoefficients
open scoped BigOperators

variable {K : Type} [Field K]
variable (X : ℕ → Type) [∀ j, AddCommGroup (X j)] [∀ j, Module K (X j)]
  [∀ j, FiniteDimensional K (X j)]

def boundaryRank (D : ∀ j, X (j+1) →ₗ[K] X j) : ℕ → ℕ
  | 0 => 0
  | j+1 => Module.finrank K (D j).range

def cycleRank (D : ∀ j, X (j+1) →ₗ[K] X j) : ℕ → ℕ
  | 0 => Module.finrank K (X 0)
  | j+1 => Module.finrank K (D j).ker

private theorem rank_nullity_chain (D : ∀ j, X (j+1) →ₗ[K] X j) (j : ℕ) :
    Module.finrank K (X j)=boundaryRank X D j+cycleRank X D j := by
  cases j with
  | zero => simp [boundaryRank,cycleRank]
  | succ j => exact (LinearMap.finrank_range_add_finrank_ker (D j)).symm

/-- Exactness at the lower real chain groups implies the precise
Euler characteristic of the kernel in the final degree. -/
theorem finite_chain_euler_kernel (D : ∀ j, X (j+1) →ₗ[K] X j) (top : ℕ)
    (exactBelow : ∀ j<top, match j with
      | 0 => LinearMap.range (D 0)=⊤
      | k+1 => LinearMap.range (D (k+1))=LinearMap.ker (D k)) :
    ((List.range (top+1)).map fun j => (-1 : Int)^(top-j)*(Module.finrank K (X j) : Int)).sum =
      (cycleRank X D top : Int) := by
  have occurrence (j : ℕ) (h : j<top) : cycleRank X D j=boundaryRank X D (j+1) := by
    cases j with
    | zero =>
      have eq := exactBelow 0 h
      simp [cycleRank,boundaryRank,eq,Submodule.finrank_top]
    | succ j =>
      have eq := exactBelow (j+1) h
      change Module.finrank K (D j).ker=Module.finrank K (D (j+1)).range
      rw [eq]
  refine rank_top_kernel
    (fun j => (Module.finrank K (X j) : Int)) (fun j => (boundaryRank X D j : Int)) top
    (cycleRank X D top : Int) rfl ?_ ?_
  · intro j hj
    rw [← occurrence j hj]
    exact_mod_cast rank_nullity_chain X D j
  · exact_mod_cast rank_nullity_chain X D top

private theorem binom_eq_choose (i j : ℕ) : binom i j=(i.choose j : Int) := by
  induction i generalizing j with
  | zero => cases j <;> simp [binom]
  | succ i ih =>
    cases j with
    | zero => simp [binom]
    | succ j => simp [binom,Nat.choose_succ_succ,ih]

def faceDegreeRank (faces : List (List E)) (boundary : List E → Bool) (d i j : ℕ) : ℕ :=
  ((faces.filter fun F => decide (F.length=j) && !boundary F).length)*(d-j).choose i

/-- The kernel Euler characteristic equals the exact relative
polynomial coefficient. All faces above the possible final degree
give zero because their annihilator is too small. -/
theorem euler_faces_coefficient (d i : ℕ) (ideg : i≤d) (faces : List (List E))
    (flag : List E → Bool) (small : ∀ F∈faces, F.length≤d) :
    ((List.range (d-i+1)).map fun j =>
      (-1 : Int)^(d-i-j)*(faceDegreeRank faces flag d i j : Int)).sum =
      coefficients d faces flag i := by
  classical
  let contrib (j : ℕ) (F : List E) :=
    if F.length=j ∧ flag F=false then (-1 : Int)^(d-i-j)*(binom (d-j) i) else 0
  have distributed (j : ℕ) : ((faces.map (contrib j)).sum)=
      (-1 : Int)^(d-i-j)*(faceDegreeRank faces flag d i j : Int) := by
    induction faces with
    | nil => simp [faceDegreeRank]
    | cons F faces ih =>
      have e := ih (fun G hg => small G (List.mem_cons_of_mem _ hg))
      by_cases degree : F.length=j <;> cases f : flag F <;>
        simp [contrib,faceDegreeRank,degree,f,Int.ofNat_mul,binom_eq_choose,add_mul,mul_add] at e ⊢ <;>
        linarith only [e]
  have sumSwap {A B : Type} (L : List A) (T : List B) (g : A → B → Int) :
      (L.map fun a => (T.map (g a)).sum).sum=(T.map fun b => (L.map fun a => g a b).sum).sum := by
    have add (p q : B → Int) :
        (T.map fun b => p b+q b).sum=(T.map p).sum+(T.map q).sum := by
      induction T <;> simp_all <;> omega
    induction L with
    | nil => induction T <;> simp_all
    | cons a L ih => simp only [List.map_cons,List.sum_cons]; rw [add,ih]
  simp only [← distributed]
  rw [sumSwap]
  unfold coefficients
  apply congrArg List.sum
  apply List.map_congr_left
  intro F hF
  have length := small F hF
  by_cases hj : F.length≤d-i
  · let amount := (-1 : Int)^(d-i-F.length)*binom (d-F.length) i
    have sign : d-i-F.length=d-F.length-i := by omega
    by_cases off : flag F
    · simp [contrib,off]
    · have atDegree : F.length∈List.range (d-i+1) := List.mem_range.mpr (by omega)
      have evaluation (L : List ℕ) (nd : L.Nodup) (hit : F.length∈L) :
          (L.map (fun j => if F.length=j then amount else 0)).sum=amount := by
        induction L with
        | nil => simp at hit
        | cons q L ih =>
          obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
          rcases List.mem_cons.mp hit with rfl | tail
          · have zeros : (L.map fun j => if F.length=j then amount else 0).sum=0 := by
              have e : (L.map fun j => if F.length=j then amount else 0)=L.map (fun _ => 0) :=
                List.map_congr_left (fun j hj => by
                  have no : F.length≠j := fun h => out (h.symm ▸ hj)
                  simp [no])
              simp [e]
            simp [zeros]
          · have ne : F.length≠q := fun h => out (h ▸ tail)
            simp [ne,ih nd tail]
      have eq : ((List.range (d-i+1)).map fun j => contrib j F)=
          (List.range (d-i+1)).map (fun j => if F.length=j then amount else 0) := by
        apply List.map_congr_left
        intro j _
        by_cases e : F.length=j <;> simp [contrib,e,amount,off]
      rw [eq,evaluation _ List.nodup_range atDegree]
      simp [amount,sign,fallingPower,off]
  · have absent (j : ℕ) (h : j∈List.range (d-i+1)) : F.length≠j := by
      have h := List.mem_range.mp h
      omega
    have z : ((List.range (d-i+1)).map fun j => contrib j F).sum=0 := by
      have e : ((List.range (d-i+1)).map fun j => contrib j F)=
          (List.range (d-i+1)).map (fun _ => (0 : Int)) :=
        List.map_congr_left (fun j hj => by simp [contrib,absent j hj])
      simp [e]
    rw [z,fallingPower_vanish (d-F.length) i (by omega)]
    split <;> rfl

variable (Y : ℕ → Type) [∀ j, AddCommGroup (Y j)] [∀ j, Module K (Y j)]
  [∀ j, FiniteDimensional K (Y j)]

/-- An injective chain map yields the required inequality on
the actual kernel dimensions at the top (including degree zero). -/
theorem cycleRank_mono (D : ∀ j, X (j+1) →ₗ[K] X j) (D' : ∀ j, Y (j+1) →ₗ[K] Y j)
    (φ : ∀ j, X j →ₗ[K] Y j) (inject : ∀ j, Function.Injective (φ j))
    (commutes : ∀ j x, D' j (φ (j+1) x)=φ j (D j x)) (i : ℕ) :
    cycleRank X D i≤cycleRank Y D' i := by
  cases i with
  | zero => exact LinearMap.finrank_le_finrank_of_injective (φ 0) (inject 0)
  | succ j =>
    let f : (D j).ker →ₗ[K] (D' j).ker :=
      ((φ (j+1)).comp (D j).ker.subtype).codRestrict (D' j).ker (fun x => by
        change D' j (φ (j+1) x.val)=0
        rw [commutes j x.val,LinearMap.mem_ker.mp x.property,map_zero])
    have inj (x y : (D j).ker) (h : f x=f y) : x=y :=
      Subtype.ext (inject _ (congrArg Subtype.val h))
    exact LinearMap.finrank_le_finrank_of_injective f inj

end Papers.StressChase
