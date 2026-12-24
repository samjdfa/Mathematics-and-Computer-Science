import MMS.Values
/-!
# Connecting a physical good to each threshold crossing

For each proper triple, one request suffices. The good appearing in the
request is in that very triple, which pays for it in the quota argument.
-/
namespace MMS
open Trees List
open scoped Classical
noncomputable section

def frame {d : ℕ} (P : Trees.Pair d) (R : ℕ) (hr : 0 < R) : Frame :=
  ⟨P.h,BaseRadix P,R,(radix_ok P.h P.T P.U).1.1,hr⟩

def Banned (A : Frame) (s : Bool) (u : ℕ) (o : Request) :=
  ∃ k r g, o = some (s,k,r,g) ∧ k < A.h ∧ (u < r ∧ r ≤ u + A.w k)

def Funds (I : Good → Item) (l : Bundle) (o : Request) :=
  ∀ s k r g, o = some (s,k,r,g) → g ∈ l ∧ I g = .boost (.mid k)

def Bill (A : Frame) (I : Good → Item) (l : Bundle) (o : Request) :=
  Funds I l o ∧ ∀ (s : Bool) (u : ℕ), u < A.M → ∀ i, 0 ≤ tot (l.map I) (Item.score A i) →
    ¬ Banned A s u o → A.C - cap s i ≤ tot (l.map I) (Item.price A s u)

def ask (A : Frame) (t : Bool) (x : X) (g : Good) : D → Request
  | .mid k => some (t,k,X.low A x,g)
  | _ => none

theorem make_request (A : Frame) (I : Good → Item) (l : Bundle)
    (valid : ∀ g ∈ l.map I, g.valid A) (hp : Proper (fun g => (I g).lab) l) :
    ∃ o, Bill A I l o := by
  obtain ⟨hl,hw⟩ := hp
  rw [worth_tot I l Item.lab] at hw
  rcases lab_form (l.map I) (by rw [length_map,hl]) hw with
    ⟨t,r,x,g,he⟩ | ⟨t,j,x,p,he⟩ | ⟨p,q,he⟩
  · have hr := valid (.z t r) (he.mem_iff.mpr (by simp))
    have hx := valid (.x t x) (he.mem_iff.mpr (by simp))
    have hg := valid (.boost g) (he.mem_iff.mpr (by simp))
    obtain ⟨id,hid,heq⟩ := mem_map.mp (he.mem_iff.mpr
      (show Item.boost g ∈ _ by simp))
    refine ⟨ask A t x id g,?_,?_⟩
    · intro s k v b ho
      cases g <;> simp [ask] at ho
      rcases ho with ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨hid,heq⟩
    · intro s u hu i hscore hno
      rw [tperm he] at hscore ⊢
      simp only [tot_cons,tot_nil,add_zero,← add_assoc] at hscore ⊢
      apply priceZ A i s t u hu r x g hr hx hg hscore
      intro heq hhit
      apply hno
      subst t
      cases g with
      | zero | best => exact False.elim hhit
      | mid k => exact ⟨k,X.low A x,id,rfl,hg,hhit⟩
  · refine ⟨none,by simp [Funds],?_⟩
    intro s u _ i hscore _
    rw [tperm he] at hscore ⊢
    simp only [tot_cons,tot_nil,add_zero,← add_assoc] at hscore ⊢
    exact priceY A i s t u j x p (valid (.y t j) (he.mem_iff.mpr (by simp)))
      (valid (.x t x) (he.mem_iff.mpr (by simp))) hscore
  · refine ⟨none,by simp [Funds],?_⟩
    intro s u _ i hscore _
    rw [tperm he] at hscore ⊢
    simp only [tot_cons,tot_nil,add_zero,← add_assoc] at hscore ⊢
    exact priceW A i s u p q hscore

end
end MMS
