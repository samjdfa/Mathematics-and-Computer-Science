import MMS.PrefixInventory
import MMS.Eligibility

open scoped BigOperators

namespace MMS

open Trees List

def High : Item → Prop
  | .z _ _ | .y _ _ | .w => True
  | _ => False

def HighSide (s : Bool) : Item → Prop
  | .z t _ | .y t _ => t = s
  | _ => False

def HighW : Item → Prop
  | .w => True
  | _ => False

theorem Roles.isHigh {I : Good → Item} {b : Bundle} (r : Roles I b) :
    High (I r.high) := by
  cases r with
  | z _ _ _ _ _ _ _ _ hh _ _ => simp [Roles.high,hh,High]
  | y _ _ _ _ _ _ _ _ hh _ _ => simp [Roles.high,hh,High]
  | w _ _ _ _ _ _ hh _ _ => simp [Roles.high,hh,High]

section Counts

variable (I : Good → Item) (p : Allocation)
  (roles : ∀ a : Fin p.length, Roles I (p.get a))

noncomputable def originalHigh (m : ℕ) : Finset Good := by
  classical
  exact (Finset.range m).filter (fun g => High (I g))

noncomputable def retainedHigh : Finset Good :=
  Finset.univ.image (fun i => (roles i).high)

noncomputable def missingHigh (m : ℕ) := originalHigh I m \ retainedHigh I p roles

theorem retainedHigh_card (hn : (flatten p).Nodup) :
    (retainedHigh I p roles).card = p.length := by
  have hi : Function.Injective (fun i => (roles i).high) :=
    fun i j h => retained_position_unique p hn (roles i).high_mem (h ▸ (roles j).high_mem)
  simp [retainedHigh,Finset.card_image_of_injective _ hi]

theorem retainedHigh_subset (m : ℕ) (hv : validAllocation m p = true) :
    retainedHigh I p roles ⊆ originalHigh I m := by
  classical
  intro g hg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
  have hvalid := List.all_eq_true.mp hv _ (List.get_mem _ _)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((valid_mem hvalid).2 _ (roles i).high_mem),(roles i).isHigh⟩

/-- Every discarded recipient frees one high good. Counting the
two side pools and W on this same retained family yields q+w. -/
theorem high_missing_budget (m n c : ℕ) (hv : validAllocation m p = true)
    (hn : (flatten p).Nodup) (ht : (originalHigh I m).card = n)
    (hl : n ≤ p.length+37*c) :
    let miss := missingHigh I p roles m
    let q₁ := (miss.filter (fun g => HighSide true (I g))).card
    let q₂ := (miss.filter (fun g => HighSide false (I g))).card
    let w := (miss.filter (fun g => HighW (I g))).card
    q₁+q₂+w ≤ 37*c := by
  classical
  let miss := missingHigh I p roles m
  let Q₁ := miss.filter (fun g => HighSide true (I g))
  let Q₂ := miss.filter (fun g => HighSide false (I g))
  let W := miss.filter (fun g => HighW (I g))
  have hcover : Q₁ ∪ Q₂ ∪ W = miss := by
    ext g
    simp only [Q₁,Q₂,W,Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro h
      have hh := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
      cases he : I g <;> simp_all [High,HighSide,HighW] <;> tauto
  have hq : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr (by
    intro g hg hh
    have h₁ := (Finset.mem_filter.mp hg).2
    have h₂ := (Finset.mem_filter.mp hh).2
    cases he : I g <;> simp_all [HighSide])
  have hw : Disjoint (Q₁ ∪ Q₂) W := Finset.disjoint_left.mpr (by
    intro g hg hh
    have hW := (Finset.mem_filter.mp hh).2
    have hside := (Finset.mem_union.mp hg).elim
      (fun h => Or.inl (Finset.mem_filter.mp h).2) (fun h => Or.inr (Finset.mem_filter.mp h).2)
    cases he : I g <;> simp_all [HighSide,HighW])
  have hsum : Q₁.card+Q₂.card+W.card = miss.card := by
    rw [← Finset.card_union_of_disjoint hq,← Finset.card_union_of_disjoint hw,hcover]
  have hM := Finset.card_sdiff_add_card_eq_card (retainedHigh_subset I p roles m hv)
  rw [retainedHigh_card I p roles hn,ht] at hM
  change Q₁.card+Q₂.card+W.card ≤ 37*c
  change miss.card+p.length=n at hM
  omega

/-- The number of retained triples in a specified high prefix is
the number of used original high labels in that prefix. -/
theorem retained_prefix_card (pred : Item → Prop) (hn : (flatten p).Nodup) :
    ((Finset.univ : Finset (Fin p.length)).filter (fun i => pred (I (roles i).high))).card =
      ((retainedHigh I p roles).filter (fun g => pred (I g))).card := by
  classical
  let map (i : Fin p.length) := (roles i).high
  have hi : Function.Injective map := fun i j h =>
    retained_position_unique p hn (roles i).high_mem (h ▸ (roles j).high_mem)
  rw [← Finset.card_image_of_injective _ hi]
  congr 1
  ext g
  simp only [retainedHigh,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,hi⟩
  · rintro ⟨⟨i,rfl⟩,hi⟩
    exact ⟨i,hi,rfl⟩

theorem prefix_loss (m : ℕ) (pred : Item → Prop) (s : Bool)
    (hSide : ∀ i, pred i → HighSide s i)
    (hn : (flatten p).Nodup) (hv : validAllocation m p = true) :
    ((originalHigh I m).filter (fun g => pred (I g))).card ≤
      ((Finset.univ : Finset (Fin p.length)).filter (fun i => pred (I (roles i).high))).card +
        ((missingHigh I p roles m).filter (fun g => HighSide s (I g))).card := by
  classical
  rw [retained_prefix_card I p roles pred hn]
  let All := (originalHigh I m).filter (fun g => pred (I g))
  let Kept := (retainedHigh I p roles).filter (fun g => pred (I g))
  let Miss := (missingHigh I p roles m).filter (fun g => HighSide s (I g))
  have hsub : All ⊆ Kept ∪ Miss := by
    intro g hg
    have hh := Finset.mem_filter.mp hg
    by_cases h : g ∈ retainedHigh I p roles
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hh.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hh.1,h⟩,hSide _ hh.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end Counts
end MMS
