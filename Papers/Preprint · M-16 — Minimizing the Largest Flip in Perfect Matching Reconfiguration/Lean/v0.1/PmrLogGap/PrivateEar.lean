import PmrLogGap.NicePath
import PmrLogGap.Ear

namespace PmrLogGap.PrivateEar

variable {B W : Type*} {r : ℕ}

abbrev Shore (A : Type*) (r : ℕ) := Option A ⊕ Fin r

/-- The internal ear vertices are numbered in pairs along the ear:
s,w₀,b₀,w₁,b₁,...,wᵣ₋₁,bᵣ₋₁,t. -/
def successor (i : Fin r) : Shore W r :=
  if h : i.val+1 < r then .inr ⟨i.val+1,h⟩ else .inl none

def Edge (adj : Option B → Option W → Prop) (r : ℕ) :
    Shore B r → Shore W r → Prop
  | .inl (some b), .inl w => adj (some b) w
  | .inl none, .inl w => adj none w
  | .inl none, .inr j => j.val = 0
  | .inl (some _), .inr _ => False
  | .inr i, w => w = .inr i ∨ w = successor i

structure Matching (adj : Option B → Option W → Prop) (r : ℕ) where
  partner : Shore B r ≃ Shore W r
  edge : ∀ b, Edge adj r b (partner b)

def UsesEnds {adj : Option B → Option W → Prop} (M : Matching adj r) : Prop :=
  ∃ j : Fin r, M.partner (.inl none) = .inr j

theorem first_ear_edge {adj : Option B → Option W → Prop}
    (M : Matching adj r) (h : UsesEnds M) (hr : 0 < r) :
    M.partner (.inl none) = .inr ⟨0,hr⟩ := by
  obtain ⟨j,hj⟩ := h
  have he := M.edge (.inl none)
  rw [hj] at he
  exact hj.trans (congrArg Sum.inr (Fin.ext he))

theorem follows_successor {adj : Option B → Option W → Prop}
    (M : Matching adj r) (h : UsesEnds M) :
    ∀ i, M.partner (.inr i) = successor i := by
  have hr : 0 < r := by obtain ⟨j,_⟩ := h; exact Nat.zero_lt_of_lt j.isLt
  intro i
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    rcases M.edge (.inr i) with he | he
    · exfalso
      by_cases hk : k = 0
      · have hi0 : i = ⟨0,hr⟩ := Fin.ext (hi.trans hk)
        have hs := first_ear_edge M h hr
        rw [← hi0] at hs
        have hf := M.partner.injective (he.trans hs.symm)
        contradiction
      · let j : Fin r := ⟨k-1,by have := i.isLt; omega⟩
        have hj : j.val+1 = i.val := by change k-1+1 = _; omega
        have hj' : j.val+1 < r := hj ▸ i.isLt
        have hprev := ih j.val (by change k-1 < k; omega) j rfl
        rw [successor,dif_pos hj'] at hprev
        have hs : (⟨j.val+1,hj'⟩ : Fin r) = i := Fin.ext hj
        rw [hs] at hprev
        have hf := M.partner.injective (he.trans hprev.symm)
        have hval := congrArg Fin.val (Sum.inr.inj hf)
        omega
    · exact he

theorem internal_pairs {adj : Option B → Option W → Prop}
    (M : Matching adj r) (h : ¬ UsesEnds M) :
    ∀ i, M.partner (.inr i) = .inr i := by
  intro i
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    obtain ⟨b,hb⟩ := M.partner.surjective (.inr i)
    cases b with
    | inl b =>
      cases b with
      | none => exact (h ⟨i,hb⟩).elim
      | some b =>
        have he := M.edge (.inl (some b))
        rw [hb] at he
        contradiction
    | inr j =>
      have he := M.edge (.inr j)
      rw [hb] at he
      rcases he with he | he
      · exact Sum.inr.inj he ▸ hb
      · unfold successor at he
        split at he
        · rename_i hj
          have hj' : j.val+1 = i.val := congrArg Fin.val (Sum.inr.inj he).symm
          have hp := ih j.val (by omega) j rfl
          rw [hp] at hb
          have heq := congrArg Fin.val (Sum.inr.inj hb)
          omega
        · contradiction

/-- A full core matching extends by pairing each interior ear pair. -/
def liftFull {adj : Option B → Option W → Prop} (M : NicePath.FullMatching adj) :
    Matching adj r where
  partner := Equiv.sumCongr M.partner (Equiv.refl _)
  edge b := by
    rcases b with (_ | b) | i
    · exact M.edge none
    · exact M.edge (some b)
    · exact Or.inl rfl

theorem liftFull_pattern {adj : Option B → Option W → Prop} (M : NicePath.FullMatching adj) :
    ¬ UsesEnds (liftFull (r := r) M) := by
  rintro ⟨j,hj⟩
  cases hj

/-- Assign the terminal and ear shore positions to integer indices.
The terminal has index zero and the inside vertices have indices 1..r. -/
def earPositions (A : Type*) (r : ℕ) :
    Fin (r+1) ≃ {x : Shore A r // x = .inl none ∨ ∃ i, x = .inr i} where
  toFun i := if h : i.val = 0
    then ⟨.inl none,Or.inl rfl⟩
    else ⟨.inr ⟨i.val-1,by have := i.isLt; omega⟩,Or.inr ⟨_,rfl⟩⟩
  invFun x := match x.val with
    | .inl _ => 0
    | .inr i => ⟨i.val+1,by have := i.isLt; omega⟩
  left_inv i := by
    simp only
    split
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  right_inv := by
    rintro ⟨x,h | ⟨i,h⟩⟩ <;> subst x <;> apply Subtype.ext <;> simp

def nextPosition (r : ℕ) : Fin (r+1) ≃ Fin (r+1) := (NicePath.previous r).symm

theorem next_first (hr : 0 < r) : nextPosition r 0 = ⟨1,by omega⟩ := by
  apply Fin.ext
  simp [nextPosition,NicePath.previous,show r ≠ 0 by omega]

theorem next_inside (i : Fin r) :
    (earPositions W r (nextPosition r ⟨i.val+1,by have := i.isLt; omega⟩)).val =
      successor i := by
  have hi := i.isLt
  by_cases h : i.val+1 < r
  · have hn : i.val+1 ≠ r := by omega
    simp [nextPosition,NicePath.previous,earPositions,successor,h,hn]
  · have hn : i.val+1 = r := by omega
    simp [nextPosition,NicePath.previous,earPositions,successor,h,hn]

def splitShore (A : Type*) (r : ℕ) : Shore A r ≃ A ⊕ Fin (r+1) where
  toFun
    | .inl (some a) => .inl a
    | .inl none => .inr 0
    | .inr i => .inr ⟨i.val+1,by have := i.isLt; omega⟩
  invFun
    | .inl a => .inl (some a)
    | .inr i => (earPositions A r i).val
  left_inv := by
    rintro ((_ | a) | i) <;> simp [earPositions]
  right_inv := by
    rintro (a | i)
    · rfl
    · by_cases h : i.val = 0
      · have : i = (0 : Fin (r+1)) := Fin.ext h
        subst i
        rfl
      · apply congrArg Sum.inr
        apply Fin.ext
        change i.val-1+1 = i.val
        omega

/-- A terminal-deleted matching extends by taking both ends of the ear,
using the cyclic successor matching on its terminal and internal vertices. -/
def liftInterior {adj : Option B → Option W → Prop} (hr : 0 < r)
    (N : NicePath.InteriorMatching adj) : Matching adj r where
  partner := (splitShore B r).trans
    ((Equiv.sumCongr N.partner (nextPosition r)).trans (splitShore W r).symm)
  edge b := by
    rcases b with (_ | b) | i
    · have he := next_first hr
      change Edge adj r (.inl none) (earPositions W r (nextPosition r 0)).val
      rw [he]
      simp [earPositions,Edge]
    · exact N.edge b
    · change Edge adj r (.inr i)
        (earPositions W r (nextPosition r ⟨i.val+1,by have := i.isLt; omega⟩)).val
      exact Or.inr (next_inside i)

theorem liftInterior_pattern {adj : Option B → Option W → Prop} (hr : 0 < r)
    (N : NicePath.InteriorMatching adj) : UsesEnds (liftInterior hr N) := by
  refine ⟨⟨0,hr⟩,?_⟩
  change (earPositions W r (nextPosition r 0)).val = _
  rw [next_first hr]
  simp [earPositions]

theorem matching_pattern_difference [Fintype B] {adj : Option B → Option W → Prop}
    (M N : Matching adj r) (h : UsesEnds M ↔ UsesEnds N) :
    (Finset.univ.filter (fun b => M.partner b ≠ N.partner b)).card ≤ Fintype.card (Option B) := by
  classical
  let core := (Finset.univ : Finset (Option B)).map
    (⟨Sum.inl,Sum.inl_injective⟩ : Option B ↪ Shore B r)
  have hs : Finset.univ.filter (fun b => M.partner b ≠ N.partner b) ⊆ core := by
    rintro (b | i) hb
    · exact Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩
    · exfalso
      have hn := (Finset.mem_filter.mp hb).2
      by_cases hm : UsesEnds M
      · exact hn ((follows_successor M hm i).trans (follows_successor N (h.mp hm) i).symm)
      · exact hn ((internal_pairs M hm i).trans (internal_pairs N (hm ∘ h.mpr) i).symm)
  simpa [core] using Finset.card_le_card hs

end PmrLogGap.PrivateEar
