import PmrLogGap.PerfectMatchingSearch
import PmrLogGap.SweepTransition

open scoped BigOperators

namespace PmrLogGap.Boundary

open RelativeRoute

variable {E V : Type*} [Fintype E] [LinearOrder E] [Fintype V] [LinearOrder V]
  (l r : E → V) (left : V → Bool)

abbrev AvailableLeft (d : V → Prop) := {x : V // left x=true ∧ ¬ d x}
abbrev AvailableRight (d : V → Prop) := {x : V // left x=false ∧ ¬ d x}

def availableLabels (K : Finset E) (x y : V) : Finset E :=
  K.filter (fun e => l e=x ∧ r e=y)

def availableAdj (K : Finset E) (d : V → Prop) (x : AvailableLeft left d)
    (y : AvailableRight left d) : Prop := (availableLabels l r K x.val y.val).Nonempty

instance (K : Finset E) (d : V → Prop) : DecidableRel (availableAdj l r left K d) :=
  fun x y => inferInstanceAs (Decidable ((availableLabels l r K x.val y.val).Nonempty))

def chosenLabel (K : Finset E) (free : Finset E) (x y : V)
    (h : (availableLabels l r K x y).Nonempty) : E :=
  let good := availableLabels l r K x y ∩ free
  if hg : good.Nonempty then good.min' hg else (availableLabels l r K x y).min' h

theorem chosenLabel_mem (K free : Finset E) (x y : V)
    (h : (availableLabels l r K x y).Nonempty) :
    chosenLabel l r K free x y h∈availableLabels l r K x y := by
  unfold chosenLabel
  dsimp only
  split
  · rename_i hg
    exact (Finset.mem_inter.mp (Finset.min'_mem _ hg)).1
  · exact Finset.min'_mem _ h

theorem chosenLabel_free_iff (K free : Finset E) (x y : V)
    (h : (availableLabels l r K x y).Nonempty) :
    chosenLabel l r K free x y h∈free ↔ (availableLabels l r K x y ∩ free).Nonempty := by
  constructor
  · intro hf
    exact ⟨_,Finset.mem_inter.mpr ⟨chosenLabel_mem l r K free x y h,hf⟩⟩
  · intro hF
    rw [chosenLabel,dif_pos hF]
    exact (Finset.mem_inter.mp (Finset.min'_mem _ hF)).2

def perfectLabels (K free : Finset E) (d : V → Prop) [DecidablePred d]
    (p : Perfect (availableAdj l r left K d)) : Finset E :=
  Finset.univ.image (fun x => chosenLabel l r K free x.val (p.val x).val (p.property x))

theorem perfectLabels_mem (K free : Finset E) (d : V → Prop) [DecidablePred d]
    (p : Perfect (availableAdj l r left K d)) (e : E) :
    e∈perfectLabels l r left K free d p ↔
      ∃ x, chosenLabel l r K free x.val (p.val x).val (p.property x)=e := by
  simp [perfectLabels]

theorem perfectLabels_covers (K free : Finset E) (d : V → Prop) [DecidablePred d]
    (hL : ∀ e∈K, left (l e)=true) (hR : ∀ e∈K, left (r e)=false)
    (p : Perfect (availableAdj l r left K d)) :
    CoversExactly l r d (perfectLabels l r left K free d p) ∧
      perfectLabels l r left K free d p ⊆ K := by
  classical
  let e (x : AvailableLeft left d) := chosenLabel l r K free x.val (p.val x).val (p.property x)
  have h (x : AvailableLeft left d) : e x∈K ∧ l (e x)=x.val ∧ r (e x)=(p.val x).val :=
    Finset.mem_filter.mp (chosenLabel_mem l r K free _ _ (p.property x))
  have hMem (a : E) : a∈perfectLabels l r left K free d p ↔ ∃ x, e x=a :=
    perfectLabels_mem l r left K free d p a
  refine ⟨?_,fun a ha => by obtain ⟨x,rfl⟩ := (hMem a).mp ha; exact (h x).1⟩
  intro v
  by_cases hd : d v
  · have hEmpty : incident l r (perfectLabels l r left K free d p) v=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha,ht⟩ := Finset.mem_filter.mp ha
      obtain ⟨x,rfl⟩ := (hMem a).mp ha
      rcases ht with ht|ht
      · exact x.property.2 (((h x).2.1.symm.trans ht).symm ▸ hd)
      · exact (p.val x).property.2 (((h x).2.2.symm.trans ht).symm ▸ hd)
    simp [hd,hEmpty]
  · cases hs : left v with
    | true =>
      let x : AvailableLeft left d := ⟨v,hs,hd⟩
      have hEq : incident l r (perfectLabels l r left K free d p) v={e x} := by
        ext a
        simp only [incident,Finset.mem_filter,Finset.mem_singleton]
        constructor
        · rintro ⟨ha,ht⟩
          obtain ⟨x',rfl⟩ := (hMem a).mp ha
          rcases ht with ht|ht
          · exact congrArg e (Subtype.ext ((h x').2.1.symm.trans ht))
          · have hh := hR _ (h x').1
            rw [ht,hs] at hh
            contradiction
        · rintro rfl
          exact ⟨(hMem _).mpr ⟨x,rfl⟩,Or.inl (h x).2.1⟩
      simp [hd,hEq]
    | false =>
      let y : AvailableRight left d := ⟨v,hs,hd⟩
      let x := p.val.symm y
      have hr : r (e x)=v := by rw [(h x).2.2,show p.val x=y from p.val.apply_symm_apply y]
      have hEq : incident l r (perfectLabels l r left K free d p) v={e x} := by
        ext a
        simp only [incident,Finset.mem_filter,Finset.mem_singleton]
        constructor
        · rintro ⟨ha,ht⟩
          obtain ⟨x',rfl⟩ := (hMem a).mp ha
          rcases ht with ht|ht
          · have hh := hL _ (h x').1
            rw [ht,hs] at hh
            contradiction
          · have hy : p.val x'=y := Subtype.ext ((h x').2.2.symm.trans ht)
            exact congrArg e (p.val.injective (hy.trans (p.val.apply_symm_apply y).symm))
        · rintro rfl
          exact ⟨(hMem _).mpr ⟨x,rfl⟩,Or.inr hr⟩
      simp [hd,hEq]

theorem unique_incident (d : V → Prop) [DecidablePred d]
    (M : Finset E) (h : CoversExactly l r d M) (v : V) (hv : ¬ d v) :
    ∃! e, e∈M ∧ Touches l r v e := by
  have hCard : (incident l r M v).card=1 := by simpa [hv] using h v
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hCard
  refine ⟨e,?_,?_⟩
  · exact Finset.mem_filter.mp (he.symm ▸ Finset.mem_singleton_self _)
  · intro a ha
    have hm := Finset.mem_filter.mpr ha
    rwa [he,Finset.mem_singleton] at hm

/-- Every feasible original edge set induces an assignment on
the undeleted shores, and each assigned pair is witnessed by
its actual selected labelled edge. -/
theorem assignment_of_edge_cover (K : Finset E) (d : V → Prop) [DecidablePred d]
    (hL : ∀ e∈K, left (l e)=true) (hR : ∀ e∈K, left (r e)=false)
    (M : Finset E) (hSub : M⊆K) (hM : CoversExactly l r d M) :
    ∃ p : Perfect (availableAdj l r left K d),
      ∀ x, ∃ e∈M, l e=x.val ∧ r e=(p.val x).val := by
  classical
  let pick (v : V) (hv : ¬ d v) := (unique_incident l r d M hM v hv).exists.choose
  have hp (v : V) (hv : ¬ d v) : pick v hv∈M ∧ Touches l r v (pick v hv) :=
    (unique_incident l r d M hM v hv).exists.choose_spec
  have hu (v : V) (hv : ¬ d v) {e : E} (he : e∈M ∧ Touches l r v e) : e=pick v hv := by
    obtain ⟨a,ha,ha'⟩ := unique_incident l r d M hM v hv
    exact (ha' e he).trans (ha' _ (hp v hv)).symm
  have hN (e : E) (he : e∈M) (v : V) (hv : Touches l r v e) : ¬ d v := by
    intro hD
    have hZero : (incident l r M v).card=0 := by simpa [hD] using hM v
    exact (Finset.card_eq_zero.mp hZero ▸ Finset.mem_filter.mpr ⟨he,hv⟩ :
      e∈(∅ : Finset E)).elim
  have hPL (x : AvailableLeft left d) : l (pick x.val x.property.2)=x.val := by
    rcases (hp x.val x.property.2).2 with h|h
    · exact h
    · have hh := hR _ (hSub (hp x.val x.property.2).1)
      rw [h,x.property.1] at hh
      contradiction
  have hPR (y : AvailableRight left d) : r (pick y.val y.property.2)=y.val := by
    rcases (hp y.val y.property.2).2 with h|h
    · have hh := hL _ (hSub (hp y.val y.property.2).1)
      rw [h,y.property.1] at hh
      contradiction
    · exact h
  let f (x : AvailableLeft left d) : AvailableRight left d :=
    let e := pick x.val x.property.2
    ⟨r e,hR _ (hSub (hp x.val x.property.2).1),hN e (hp x.val x.property.2).1 _ (Or.inr rfl)⟩
  let g (y : AvailableRight left d) : AvailableLeft left d :=
    let e := pick y.val y.property.2
    ⟨l e,hL _ (hSub (hp y.val y.property.2).1),hN e (hp y.val y.property.2).1 _ (Or.inl rfl)⟩
  have hf (x) : g (f x)=x := by
    apply Subtype.ext
    change l (pick (f x).val (f x).property.2)=x.val
    rw [← hu (f x).val (f x).property.2 ⟨(hp x.val x.property.2).1,Or.inr rfl⟩]
    exact hPL x
  have hg (y) : f (g y)=y := by
    apply Subtype.ext
    change r (pick (g y).val (g y).property.2)=y.val
    rw [← hu (g y).val (g y).property.2 ⟨(hp y.val y.property.2).1,Or.inl rfl⟩]
    exact hPR y
  let p : Perfect (availableAdj l r left K d) :=
    ⟨⟨f,g,hf,hg⟩,fun x => ⟨_,Finset.mem_filter.mpr
      ⟨hSub (hp x.val x.property.2).1,hPL x,rfl⟩⟩⟩
  exact ⟨p,fun x => ⟨pick x.val x.property.2,(hp x.val x.property.2).1,hPL x,rfl⟩⟩

end PmrLogGap.Boundary
