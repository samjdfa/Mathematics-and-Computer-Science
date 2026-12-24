import P1_PrescribedSubsets.Proofs.Quotas
/-! Section 6 in coordinates. J indexes (a,L,b,R). The first two groups
in I index (a,b,L) and (a,b,R). The two final labels carry h and c. -/
namespace BasisExchange.P1.Blocks
open Set Realize
noncomputable section
variable {K : Type} [Field K] {n : ℕ}
set_option maxHeartbeats 3000000
abbrev D (n : ℕ) := Option (Fin n)
abbrev J (n : ℕ) := D n ⊕ D n
abbrev Gp (n : ℕ) := Option (D n)
abbrev I (n : ℕ) := Gp n ⊕ Gp n ⊕ Bool

def a (w : J n → K) := w (.inl none)
def b (w : J n → K) := w (.inr none)
def l (w : J n → K) (j : Fin n) := w (.inl (some j))
def r (w : J n → K) (j : Fin n) := w (.inr (some j))
def rho (w : J n → K) := ∑ j, r w j
def h (w : J n → K) := a w + ∑ j, l w j
def c (w : J n → K) := a w - b w + rho w
def t (w : J n → K) := h w + b w - rho w

def input (w : J n → K) : I n → K
  | .inl none => a w - t w
  | .inl (some none) => b w - (t w + rho w)
  | .inl (some (some j)) => l w j - t w
  | .inr (.inl none) => a w
  | .inr (.inl (some none)) => b w
  | .inr (.inl (some (some j))) => r w j
  | .inr (.inr false) => h w
  | .inr (.inr true) => c w

def va (y : I n → K) := y (.inr (.inl none))
def vb (y : I n → K) := y (.inr (.inl (some none)))
def vr (y : I n → K) (j : Fin n) := y (.inr (.inl (some (some j))))
def vs (y : I n → K) := vb y - ∑ j, vr y j
def vh (y : I n → K) := y (.inr (.inr false))
def vc (y : I n → K) := y (.inr (.inr true))

def output (y : I n → K) : J n → K
  | .inl none => y (.inl none) + vs y + vh y
  | .inl (some j) => y (.inl (some (some j))) + vs y + vh y
  | .inr none => y (.inl (some none)) + va y + (∑ j, vr y j) + vh y - vc y
  | .inr (some j) => vr y j - (va y - vs y) + vc y

def embed (w : D n → K) : J n → K
  | .inl _ => w none
  | .inr none => w none + ∑ j : Fin n, w (some j)
  | .inr (some j) => w (some j)

def quotient (w : J n → K) : D n → K
  | none => c w
  | some j => l w j - a w

def T (K : Type) [Field K] (n : ℕ) : (J n → K) →ₗ[K] (I n → K) where
  toFun := input
  map_add' := by
    intro w z
    funext i
    rcases i with (_|(_|i))|((_|(_|i))|(_|_)) <;>
      simp [input,t,c,h,rho,a,b,l,r,Finset.sum_add_distrib] <;> ring
  map_smul' := by
    intro x w
    funext i
    rcases i with (_|(_|i))|((_|(_|i))|(_|_)) <;>
      simp [input,t,c,h,rho,a,b,l,r,← Finset.mul_sum] <;> ring

def U (K : Type) [Field K] (n : ℕ) : (I n → K) →ₗ[K] (J n → K) where
  toFun := output
  map_add' := by
    intro w z
    funext i
    rcases i with (_|i)|(_|i) <;>
      simp [output,vs,va,vb,vr,vh,vc,Finset.sum_add_distrib] <;> ring
  map_smul' := by
    intro x w
    funext i
    rcases i with (_|i)|(_|i) <;>
      simp [output,vs,va,vb,vr,vh,vc,← Finset.mul_sum] <;> ring

def P (K : Type) [Field K] (n : ℕ) : (D n → K) →ₗ[K] (J n → K) where
  toFun := embed
  map_add' := by
    intro w z
    funext i
    rcases i with (_|i)|(_|i) <;> simp [embed,Finset.sum_add_distrib]; ring
  map_smul' := by
    intro x w
    funext i
    rcases i with (_|i)|(_|i) <;> simp [embed,← Finset.mul_sum]; ring

def Q (K : Type) [Field K] (n : ℕ) : (J n → K) →ₗ[K] (D n → K) where
  toFun := quotient
  map_add' := by
    intro w z
    funext i
    cases i <;> simp [quotient,c,rho,a,b,l,r,Finset.sum_add_distrib] <;> ring
  map_smul' := by
    intro x w
    funext i
    cases i <;> simp [quotient,c,rho,a,b,l,r,← Finset.mul_sum] <;> ring

theorem identity (w : J n → K) : U K n (T K n w) = w := by
  change output (input w) = w
  funext i
  rcases i with (_|i)|(_|i) <;>
    simp [output,vs,va,vb,vr,vh,vc,input,t,c,rho,r,l,a,b] <;> ring

theorem injective : Function.Injective (P K n) := by
  intro w z h
  funext i
  cases i with
  | none => exact congrFun h (.inl none)
  | some j => exact congrFun h (.inr (some j))

theorem surjective : Function.Surjective (Q K n) := by
  intro w
  let z : J n → K
    | .inl none => 0
    | .inl (some j) => w (some j)
    | .inr none => -w none
    | .inr (some _) => 0
  refine ⟨z,?_⟩
  change quotient z = w
  funext i
  cases i <;> simp [quotient,c,rho,a,b,l,r,z]

def G (n : ℕ) : Set (I n) := range Sum.inl
def H (n : ℕ) : Set (I n) := range (fun i : Gp n => Sum.inr (Sum.inl i))

theorem disjoint (n : ℕ) : Disjoint (G n) (H n) := by
  rw [disjoint_left]; rintro _ ⟨i,rfl⟩ ⟨j,h⟩; cases h

theorem offH (hn : (n : K) = -1) (w : D n → K) :
    ∀ i ∉ H n, T K n (P K n w) i = 0 := by
  have hh : h (embed w) = 0 := by simp [h,a,l,embed,nsmul_eq_mul,hn]
  have hc : c (embed w) = 0 := by simp [c,a,b,rho,r,embed]
  have ht : t (embed w) = w none := by simp [t,hh,b,rho,r,embed]
  intro i hi
  change input (embed w) i = 0
  rcases i with (_|(_|i))|(i|(_|_))
  · simp [input,ht,a,embed]
  · simp [input,ht,b,embed,rho,r]
  · simp [input,ht,l,embed]
  · exact (hi ⟨i,rfl⟩).elim
  · exact hh
  · exact hc

theorem offG (hn : (n : K) = -1) : ∀ i ∉ G n, Q K n (U K n (unitVec K i)) = 0 := by
  intro i hi
  have hh : ∀ j : Gp n, unitVec K i (Sum.inl j) = 0 := fun j =>
    (unit_apply _ _).trans (if_neg (fun eq => hi ⟨j,eq⟩))
  let y := unitVec K i
  change quotient (output y) = 0
  funext j
  cases j with
  | some j =>
    change output y (.inl (some j)) - output y (.inl none) = 0
    simp only [output,show ∀ j : Gp n, y (.inl j) = 0 from hh,sub_self]
  | none =>
    change c (output y) = 0
    simp only [c,rho,r,a,b,output,show ∀ j : Gp n, y (.inl j) = 0 from hh,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,hn]
    ring

theorem diagonal (K : Type) [Field K] (n : ℕ) :
    ∀ i ∈ G n ∪ H n, ∀ j, U K n (unitVec K i) j = 0 ∨ T K n (unitVec K j) i = 0 := by
  rintro i (⟨g,rfl⟩|⟨g,rfl⟩) j
  all_goals
    change output (unitVec K _) j = 0 ∨ input (unitVec K j) _ = 0
    rcases g with _|(_|g) <;> rcases j with (_|j)|(_|j) <;>
      simp [input,output,va,vs,vr,vb,vh,vc,t,c,h,rho,r,l,a,b,unit_apply]
  all_goals first | tauto | (by_cases e : j = g <;> simp [e,Ne.symm,eq_comm] at *)

end
end BasisExchange.P1.Blocks
