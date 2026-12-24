import MMS.RetainedPrefixCounts

open scoped BigOperators

namespace MMS

variable (I : Good → Item) (p : Allocation)
variable (roles : ∀ a : Fin p.length, Roles I (p.get a))
variable (group : Fin p.length → Bool)

noncomputable def assignedW (I : Good → Item) (p : Allocation)
    (roles : ∀ a : Fin p.length, Roles I (p.get a)) : Finset (Fin p.length) := by
  classical
  exact Finset.univ.filter (fun i => I (roles i).high = .w)

theorem W_inventory_retained (m J : ℕ) (hn : (flatten p).Nodup)
    (hv : validAllocation m p = true) (hh : (inventory I m HighW).card = J) :
    let w := ((missingHigh I p roles m).filter (fun g => HighW (I g))).card
    (assignedW I p roles).card+w = J := by
  classical
  have he : assignedW I p roles =
      (Finset.univ : Finset (Fin p.length)).filter (fun i => HighW (I (roles i).high)) := by
    ext i
    cases h : I (roles i).high <;> simp [assignedW,HighW,h]
  have hAll : inventory I m HighW = (originalHigh I m).filter (fun g => HighW (I g)) := by
    ext g
    cases h : I g <;> simp [inventory,originalHigh,High,HighW,h]
  rw [he,retained_prefix_card I p roles HighW hn,← hh,hAll]
  let used := (retainedHigh I p roles).filter (fun g => HighW (I g))
  let orig := (originalHigh I m).filter (fun g => HighW (I g))
  have hsub : used ⊆ orig := by
    intro g hg
    exact Finset.mem_filter.mpr ⟨retainedHigh_subset I p roles m hv (Finset.mem_filter.mp hg).1,
      (Finset.mem_filter.mp hg).2⟩
  have hmiss : orig \ used = (missingHigh I p roles m).filter (fun g => HighW (I g)) := by
    ext g
    simp only [orig,used,missingHigh,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  change used.card+_ = orig.card
  rw [← hmiss,add_comm]
  exact Finset.card_sdiff_add_card_eq_card hsub

/-- Current-index and sign uniqueness allow the two prefix counts
to be summed. The preferred-good charge then gives the third count
on the same original retained family. -/
theorem three_retained_counts (A : Frame) (m R d loss best : ℕ)
    (s : Bool) (J : ℕ) (hJ : J = R*d)
    (valid : validAllocation m p = true) (disjoint : (flatten p).Nodup)
    (hScores : ∀ i, 0 ≤ tot ((p.get i).map I) (Item.score A (group i)))
    (hZ : ∀ j < R, d-(loss+best) ≤ (countedZ I p roles group s j).card)
    (hY : ∀ j < R, d-(loss+best) ≤ (countedY I p roles group s j).card)
    (hP : (inventory I m (fun u => u = .p s true)).card = J)
    (hW : (inventory I m HighW).card = J) :
    let nS := ((Finset.univ : Finset (Fin p.length)).filter (fun i => group i=s)).card
    let w := ((missingHigh I p roles m).filter (fun g => HighW (I g))).card
    let U := R*(d-(loss+best))
    U+U+(U-w) ≤ nS := by
  classical
  let Z := (Finset.range R).biUnion (countedZ I p roles group s)
  let Y := (Finset.range R).biUnion (countedY I p roles group s)
  let Ws := (assignedW I p roles).filter (fun i => group i=s)
  let Wo := (assignedW I p roles).filter (fun i => group i≠s)
  let U := R*(d-(loss+best))
  have hPlusUnique (i : Fin p.length) (j k : ℕ)
      (hj : Uses I (XPlus s j) (roles i).xPartner) (hk : Uses I (XPlus s k) (roles i).xPartner) :
      j=k := by
    obtain ⟨x,hx,hxk⟩ := hj
    obtain ⟨y,hy,hyk⟩ := hk
    have hxy := Option.some.inj (hx.symm.trans hy)
    subst y
    exact X.ix.inj (Item.x.inj (hxk.symm.trans hyk)).2 |>.1
  have hMinusUnique (i : Fin p.length) (j k : ℕ)
      (hj : Uses I (XMinus s j) (roles i).xPartner) (hk : Uses I (XMinus s k) (roles i).xPartner) :
      j=k := by
    obtain ⟨x,hx,hxk⟩ := hj
    obtain ⟨y,hy,hyk⟩ := hk
    have hxy := Option.some.inj (hx.symm.trans hy)
    subst y
    exact X.ix.inj (Item.x.inj (hxk.symm.trans hyk)).2 |>.1
  have hZDis : (↑(Finset.range R) : Set ℕ).PairwiseDisjoint (countedZ I p roles group s) := by
    intro j _ k _ hne
    exact Finset.disjoint_left.mpr (fun i hi hk =>
      hne (hPlusUnique i j k (Finset.mem_filter.mp hi).2.2.2 (Finset.mem_filter.mp hk).2.2.2))
  have hYDis : (↑(Finset.range R) : Set ℕ).PairwiseDisjoint (countedY I p roles group s) := by
    intro j _ k _ hne
    exact Finset.disjoint_left.mpr (fun i hi hk =>
      hne (hMinusUnique i j k (Finset.mem_filter.mp hi).2.2.2.1 (Finset.mem_filter.mp hk).2.2.2.1))
  have hZCard : U ≤ Z.card := by
    rw [Z,Finset.card_biUnion hZDis]
    simpa [U] using Finset.sum_le_sum (fun j hj => hZ j (Finset.mem_range.mp hj))
  have hYCard : U ≤ Y.card := by
    rw [Y,Finset.card_biUnion hYDis]
    simpa [U] using Finset.sum_le_sum (fun j hj => hY j (Finset.mem_range.mp hj))
  have hZtype (i : Fin p.length) (hi : i ∈ Z) :
      group i=s ∧ ∃ row, I (roles i).high = .z s row := by
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨h,ht,_⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨h,?_⟩
    cases he : I (roles i).high <;> simp_all [ZPrefix]
  have hYtype (i : Fin p.length) (hi : i ∈ Y) :
      group i=s ∧ ∃ j, I (roles i).high = .y s j := by
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    exact ⟨(Finset.mem_filter.mp hj).2.1,j,(Finset.mem_filter.mp hj).2.2.1⟩
  have hPref (i : Fin p.length) (hi : i ∈ Y ∪ Wo) :
      ∃ g ∈ inventory I m (fun u => u = .p s true), (roles i).pPartner s = some g := by
    have hUse : Uses I (fun u => u=.p s true) ((roles i).pPartner s) := by
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
        exact (Finset.mem_filter.mp hj).2.2.2.2
      · obtain ⟨hi,hDiff⟩ := Finset.mem_filter.mp hi
        exact other_W_uses_preferred A s (group i) (roles i) hDiff.symm
          (hScores i) (Finset.mem_filter.mp hi).2
    obtain ⟨g,hg,he⟩ := hUse
    have hV := List.all_eq_true.mp valid _ (List.get_mem p i)
    have hm := (valid_mem hV).2 g ((roles i).p_mem s hg)
    exact ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,he⟩,hg⟩
  have hDisYW : Disjoint Y Wo := Finset.disjoint_left.mpr (by
    intro i hi hw
    obtain ⟨_,j,hj⟩ := hYtype i hi
    have H := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    rw [hj] at H
    contradiction)
  let w := ((missingHigh I p roles m).filter (fun g => HighW (I g))).card
  have hAllW := W_inventory_retained I p roles m J disjoint valid hW
  have hIncl : assignedW I p roles ⊆ Ws ∪ Wo := by
    intro i hi
    by_cases h : group i=s
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  have hWCard : U-w ≤ Ws.card := PrefixCounts.third_count Y Wo _ Ws _
    (fun i => (roles i).pPartner s) J U w hYCard hP (by omega) hIncl hDisYW hPref
    ((retained_role_injections I p disjoint roles).2.2 s)
  have hDisZY : Disjoint Z Y := Finset.disjoint_left.mpr (by
    intro i hi hj
    obtain ⟨_,r,hr⟩ := hZtype i hi
    obtain ⟨_,j,hj⟩ := hYtype i hj
    rw [hr] at hj
    contradiction)
  have hDisW : Disjoint (Z ∪ Y) Ws := Finset.disjoint_left.mpr (by
    intro i hi hj
    have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨_,r,hr⟩ := hZtype i h
      rw [hr] at hw
      contradiction
    · obtain ⟨_,j,hj⟩ := hYtype i h
      rw [hj] at hw
      contradiction)
  have hSub : (Z ∪ Y) ∪ Ws ⊆ (Finset.univ : Finset (Fin p.length)).filter (fun i => group i=s) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hi with hj | hj
    · rcases Finset.mem_union.mp hj with h | h
      · exact (hZtype i h).1
      · exact (hYtype i h).1
    · exact (Finset.mem_filter.mp hj).2
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDisW,Finset.card_union_of_disjoint hDisZY] at hCard
  omega

end MMS
