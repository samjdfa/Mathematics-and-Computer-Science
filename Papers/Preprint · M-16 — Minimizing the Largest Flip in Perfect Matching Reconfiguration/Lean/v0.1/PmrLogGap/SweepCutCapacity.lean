import PmrLogGap.BoundaryMass

namespace PmrLogGap.Boundary

variable {L R : Type*} [Fintype L] [Fintype R]

/-- The two directional crossing counts differ by the covered
prefix imbalance of any matching. -/
theorem crossing_card_balance (F : L ≃ R) (P : Finset L) (Q : Finset R) :
    let out := P.filter (fun x => F x∉Q)
    let into := Finset.univ.filter (fun x => x∉P ∧ F x∈Q)
    out.card+Q.card=into.card+P.card := by
  classical
  dsimp only
  let out := P.filter (fun x => F x∉Q)
  let into := Finset.univ.filter (fun x => x∉P ∧ F x∈Q)
  let stay := P.filter (fun x => F x∈Q)
  have hu₁ : stay∪out=P := by ext x; simp [stay,out]; tauto
  have hd₁ : Disjoint stay out := Finset.disjoint_left.mpr
    (fun _ ha hb => (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2)
  have hu₂ : (stay∪into).map F.toEmbedding=Q := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      exact (Finset.mem_union.mp hx).elim (fun h => (Finset.mem_filter.mp h).2)
        (fun h => (Finset.mem_filter.mp h).2.2)
    · intro hy
      obtain ⟨x,rfl⟩ := F.surjective y
      refine Finset.mem_map.mpr ⟨x,?_,rfl⟩
      by_cases hx : x∈P
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hy⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hy⟩)
  have hd₂ : Disjoint stay into := Finset.disjoint_left.mpr
    (fun _ ha hb => (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp ha).1)
  have h₁ := congrArg Finset.card hu₁
  have h₂ := congrArg Finset.card hu₂
  rw [Finset.card_union_of_disjoint hd₁] at h₁
  rw [Finset.card_map,Finset.card_union_of_disjoint hd₂] at h₂
  change out.card+Q.card=into.card+P.card
  omega

/-- Removing the two deletion sets from a cut changes its
covered imbalance by at most the combined shorewise union.
Each deletion predicate is counted only on the appropriate shore. -/
theorem covered_imbalance_comparison (P : Finset L) (Q : Finset R)
    (AL BL : Finset L) (AR BR : Finset R) (u : ℕ)
    (hUnion : (AL∪BL).card+(AR∪BR).card≤u)
    (hBest : (Q \ BR).card≤(P \ BL).card) :
    (Q \ AR).card≤(P \ AL).card+u := by
  classical
  have split {X : Type*} [DecidableEq X] (S D : Finset X) :
      (S \ D).card+(S∩D).card=S.card := by
    have hSub : S∩D⊆S := Finset.inter_subset_left
    have hEq : S \ (S∩D)=S \ D := by ext x; simp; tauto
    simpa only [hEq] using Finset.card_sdiff_add_card_eq_card hSub
  have ha := split P AL
  have hb := split P BL
  have hc := split Q AR
  have hd := split Q BR
  have hL : (P∩AL).card≤(AL∪BL).card :=
    Finset.card_le_card (Finset.inter_subset_right.trans (Finset.subset_union_left))
  have hR : (Q∩BR).card≤(AR∪BR).card :=
    Finset.card_le_card (Finset.inter_subset_right.trans (Finset.subset_union_right))
  omega

/-- At a selected level the outward edges of any matching use
either an exceptional left vertex or a charged left vertex
on precisely the final level. Inward edges are bounded by the
covered imbalance, giving the manuscript's exact capacity. -/
theorem binary_cut_capacity (F : L ≃ R) (P : Finset L) (Q : Finset R)
    (πL : L → ℤ) (πR : R → ℤ) (cost : L → R → ℕ) (level : ℤ)
    (bad charged : Finset L) (u t : ℕ)
    (hBad : bad.card≤u) (hCharge : (charged.filter (fun x => πL x=level)).card≤u*t)
    (hBin : ∀ x y, cost x y≤1)
    (hPos : ∀ x y, cost x y=1 → x∈charged)
    (hEdge : ∀ x∈P, F x∉Q → x∉bad →
      πL x-πR (F x)≤(cost x (F x):ℤ) ∧ level≤πL x ∧ πR (F x)<level)
    (hImbalance : Q.card≤P.card+u) :
    (Finset.univ.filter (fun x => (x∈P ∧ F x∉Q) ∨ (x∉P ∧ F x∈Q))).card≤
      2*u*t+3*u := by
  classical
  let out := P.filter (fun x => F x∉Q)
  let into := Finset.univ.filter (fun x => x∉P ∧ F x∈Q)
  have hOut : out⊆bad∪charged.filter (fun x => πL x=level) := by
    intro x hx
    by_cases h : x∈bad
    · exact Finset.mem_union_left _ h
    · obtain ⟨hP,hQ⟩ := Finset.mem_filter.mp hx
      obtain ⟨he,hl,hr⟩ := hEdge x hP hQ h
      have hb := hBin x (F x)
      have hc : cost x (F x)=1 := by omega
      have hEq : πL x=level := by omega
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hPos _ _ hc,hEq⟩)
  have hO := (Finset.card_le_card hOut).trans (Finset.card_union_le _ _)
  have hB := crossing_card_balance F P Q
  change out.card+Q.card=into.card+P.card at hB
  have hC : Finset.univ.filter (fun x => (x∈P ∧ F x∉Q) ∨ (x∉P ∧ F x∈Q))=out∪into := by
    ext x
    simp [out,into]
  have dis : Disjoint out into := Finset.disjoint_left.mpr
    (fun _ ho hi => (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp ho).1)
  rw [hC,Finset.card_union_of_disjoint dis]
  omega

end PmrLogGap.Boundary
