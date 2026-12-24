import PmrLogGap.SweepCanonicalEdges

namespace PmrLogGap.Boundary

variable {E V : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]

theorem suffix_marks_iff (l r : E → V) (Z : Finset V) (M N : Finset E)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (del : Finset V) (hDel : ∀ x∈Z, x∈del ↔ dM x ∨ dN x) (x : Z) :
    x.val∈suffixMarks l r Z (crossingEdges l r Z (M∪N)) del ↔
      SuffixMarked l r Z M N dM dN x := by
  classical
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨e,he,hx⟩ := Finset.mem_image.mp h
      obtain ⟨he,hc⟩ := Finset.mem_filter.mp he
      rcases hc with ⟨hl,hr⟩|⟨hl,hr⟩
      · have heq : l e=x.val := by simpa [hl] using hx
        exact Or.inr (Or.inr ⟨e,he,Or.inl heq,Or.inr hr⟩)
      · have heq : r e=x.val := by simpa [hl] using hx
        exact Or.inr (Or.inr ⟨e,he,Or.inr heq,Or.inl hl⟩)
    · exact ((hDel x.val x.property).mp (Finset.mem_inter.mp h).1).elim Or.inl (fun h => Or.inr (Or.inl h))
  · rintro (h|h|⟨e,he,hx,hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(hDel x.val x.property).mpr (Or.inl h),x.property⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(hDel x.val x.property).mpr (Or.inr h),x.property⟩)
    · apply Finset.mem_union_left _
      rcases hx with h|h
      · have hl : l e∈Z := h.symm ▸ x.property
        have hr := hc.resolve_left (not_not_intro hl)
        exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,Or.inl ⟨hl,hr⟩⟩,by simp [hl,h]⟩
      · have hr : r e∈Z := h.symm ▸ x.property
        have hl := hc.resolve_right (not_not_intro hr)
        exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,Or.inr ⟨hl,hr⟩⟩,by simp [hl,h]⟩

private theorem suffix_guess_of_relation (Z marks : Finset V) (side : V → Bool)
    (R : marks → marks → Option Z → Prop)
    (hSym : ∀ x y a, R x y a → R y x a)
    (hUnique : ∀ x y a y' a', R x y a → R x y' a' → (y,a)=(y',a'))
    (hDistinct : ∀ x y a, R x y a → x≠y)
    (hParity : ∀ x y a, R x y a → (a=none ↔ side x.val≠side y.val))
    (hShore : ∀ x y a, R x y (some a) → side a.val≠side x.val)
    (hUnmarked : ∀ x y a, R x y (some a) → a.val∉marks)
    (hInj : ∀ x y x' y' a, R x y (some a) → R x' y' (some a) → x'=x ∨ x'=y) :
    ∃ D : SuffixGuess Z marks side, ∀ x y a, D.partner x=some (y,a) ↔ R x y a := by
  classical
  let p (x : marks) : Option (marks × Option Z) :=
    if h : ∃ z : marks × Option Z, R x z.1 z.2 then some (Classical.choose h) else none
  have hp (x y : marks) (a : Option Z) : p x=some (y,a) ↔ R x y a := by
    unfold p
    split
    · rename_i h
      have hh := Classical.choose_spec h
      constructor
      · intro he
        have h' := Option.some.inj he
        simpa only [h'] using hh
      · intro he
        exact congrArg some (hUnique x _ _ y a hh he)
    · rename_i h
      exact iff_of_false (by simp) (fun he => h ⟨(y,a),he⟩)
  exact ⟨⟨p,fun x y a h => (hp y x a).mpr (hSym x y a ((hp x y a).mp h)),
    fun x y a h => hDistinct x y a ((hp x y a).mp h),
    fun x y a h => hParity x y a ((hp x y a).mp h),
    fun x y a h => hShore x y a ((hp x y (some a)).mp h),
    fun x y a h => hUnmarked x y a ((hp x y (some a)).mp h),
    fun x y x' y' a h h' => hInj x y x' y' a ((hp x y (some a)).mp h) ((hp x' y' (some a)).mp h')⟩,hp⟩

namespace MarkedPathInventory

variable {Z marks : Finset V} {arc : Z → Z → Prop} {marked : Z → Prop}

abbrev Source (arc : Z → Z → Prop) (marked : Z → Prop) :=
  {x : Z // marked x ∧ ∃ y, arc x y}

def component (I : MarkedPathInventory arc marked) (s : Source arc marked) :
    MarkedDirectedPath arc marked s.val := I.path s.val s.property.1 s.property.2

def firstMark (I : MarkedPathInventory arc marked)
    (hm : ∀ x : Z, x.val∈marks ↔ marked x) (s : Source arc marked) : marks :=
  ⟨s.val.val,(hm s.val).mpr s.property.1⟩

def lastMark (I : MarkedPathInventory arc marked)
    (hm : ∀ x : Z, x.val∈marks ↔ marked x) (s : Source arc marked) : marks :=
  ⟨(I.component s).finish.val,(hm _).mpr (I.component s).last_marked⟩

theorem source_has_no_incoming (I : MarkedPathInventory arc marked) (s : Source arc marked) :
    ¬∃ x, arc x s.val := fun hi => I.no_through _ s.property.1 hi s.property.2

theorem range_disjoint (I : MarkedPathInventory arc marked) {a b : Source arc marked} (h : a≠b) :
    Disjoint (Set.range (I.component a).vertex) (Set.range (I.component b).vertex) :=
  (I.component a).different_source_ranges (I.component b)
    (fun he => h (Subtype.ext he)) (I.source_has_no_incoming b)

theorem firstMark_injective (I : MarkedPathInventory arc marked)
    (hm : ∀ x : Z, x.val∈marks ↔ marked x) : Function.Injective (I.firstMark hm) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg Subtype.val h))

theorem lastMark_injective (I : MarkedPathInventory arc marked)
    (hm : ∀ x : Z, x.val∈marks ↔ marked x) : Function.Injective (I.lastMark hm) := by
  intro a b h
  by_contra hn
  have he : (I.component a).finish=(I.component b).finish := Subtype.ext (congrArg Subtype.val h)
  exact Set.disjoint_left.mp (I.range_disjoint hn) (I.component a).finish_mem
    (he.symm ▸ (I.component b).finish_mem)

theorem firstMark_ne_lastMark (I : MarkedPathInventory arc marked)
    (hm : ∀ x : Z, x.val∈marks ↔ marked x) (a b : Source arc marked) :
    I.firstMark hm a≠I.lastMark hm b := by
  intro h
  have he : a.val=(I.component b).finish := Subtype.ext (congrArg Subtype.val h)
  obtain ⟨x,hx⟩ := (I.component b).finish_incoming
  exact I.source_has_no_incoming a ⟨x,he.symm ▸ hx⟩

def pathMiddle (I : MarkedPathInventory arc marked) (s : Source arc marked) : Option Z :=
  if (I.component s).extra%2=0 then none else some ((I.component s).vertex 1)

theorem pathMiddle_inside (I : MarkedPathInventory arc marked) (s : Source arc marked) (j : Z)
    (h : I.pathMiddle s=some j) :
    j=(I.component s).vertex 1 ∧ 1<(I.component s).extra+1 := by
  unfold pathMiddle at h
  split at h
  · contradiction
  · rename_i hn
    exact ⟨(Option.some.inj h).symm,by omega⟩

/-- Each actual closed suffix path contributes exactly one
pair to the guess. Its optional interior is the first
interior vertex of the original path. -/
theorem to_suffix_guess (I : MarkedPathInventory arc marked) (side : V → Bool)
    (hm : ∀ x : Z, x.val∈marks ↔ marked x)
    (hSide : ∀ a b : Z, arc a b → side a.val≠side b.val) :
    ∃ D : SuffixGuess Z marks side, ∀ x y j,
      D.partner x=some (y,j) ↔ ∃ s : Source arc marked,
        j=I.pathMiddle s ∧
        ((x=I.firstMark hm s ∧ y=I.lastMark hm s) ∨ (x=I.lastMark hm s ∧ y=I.firstMark hm s)) := by
  classical
  let f := I.firstMark hm
  let g := I.lastMark hm
  let mid := I.pathMiddle
  let R (x y : marks) (j : Option Z) :=
    ∃ s : Source arc marked, j=mid s ∧ ((x=f s ∧ y=g s) ∨ (x=g s ∧ y=f s))
  have hDis (x y : Source arc marked) : f x≠g y := I.firstMark_ne_lastMark hm x y
  have hPar (s : Source arc marked) : mid s=none ↔ side (f s).val≠side (g s).val := by
    have h := (I.component s).odd_iff_opposite (fun x => side x.val) hSide
    simpa [mid,pathMiddle,f,g,firstMark,lastMark] using h
  have hInner (s : Source arc marked) (a : Z) (hj : some a=mid s) :
      side a.val≠side (f s).val ∧ side a.val≠side (g s).val ∧ a.val∉marks := by
    obtain ⟨ha,hPos⟩ := I.pathMiddle_inside s a hj.symm
    have hStep := hSide _ _ ((I.component s).steps 0)
    change side ((I.component s).vertex 0).val≠side ((I.component s).vertex 1).val at hStep
    rw [(I.component s).first,← ha] at hStep
    have hEnds : side (f s).val=side (g s).val := by
      by_contra hn
      have h := (hPar s).mpr hn
      rw [← hj] at h
      contradiction
    have hl : side a.val≠side (f s).val := hStep.symm
    refine ⟨hl,hEnds ▸ hl,fun h => ?_⟩
    rw [ha] at h
    exact (I.component s).interior 1 (by decide) hPos ((hm _).mp h)
  apply suffix_guess_of_relation Z marks side R
  · rintro x y j ⟨s,hj,h⟩
    exact ⟨s,hj,h.elim (fun ⟨h₁,h₂⟩ => Or.inr ⟨h₂,h₁⟩)
      (fun ⟨h₁,h₂⟩ => Or.inl ⟨h₂,h₁⟩)⟩
  · rintro x y a y' a' ⟨s,rfl,⟨hs,rfl⟩|⟨hs,rfl⟩⟩ ⟨t,rfl,⟨ht,rfl⟩|⟨ht,rfl⟩⟩
    · rw [I.firstMark_injective hm (hs.symm.trans ht)]
    · exact (hDis s t (hs.symm.trans ht)).elim
    · exact (hDis t s (ht.symm.trans hs)).elim
    · rw [I.lastMark_injective hm (hs.symm.trans ht)]
  · rintro x y j ⟨s,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact hDis s s
    · exact (hDis s s).symm
  · rintro x y j ⟨s,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact hPar s
    · exact (hPar s).trans ne_comm
  · rintro x y j ⟨s,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (hInner s j hj).1
    · exact (hInner s j hj).2.1
  · rintro x y j ⟨s,hj,_⟩
    exact (hInner s j hj).2.2
  · rintro x y x' y' j ⟨s,hj,hs⟩ ⟨t,hj',ht⟩
    have he : s=t := by
      by_contra hn
      have ha := (I.pathMiddle_inside s j hj.symm).1
      have hb := (I.pathMiddle_inside t j hj'.symm).1
      exact Set.disjoint_left.mp (I.range_disjoint hn) (show j∈Set.range (I.component s).vertex from ⟨1,ha.symm⟩)
        (show j∈Set.range (I.component t).vertex from ⟨1,hb.symm⟩)
    subst t
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

end MarkedPathInventory
end PmrLogGap.Boundary
