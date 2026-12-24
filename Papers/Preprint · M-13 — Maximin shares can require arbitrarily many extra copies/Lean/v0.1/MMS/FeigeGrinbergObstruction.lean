import MMS.FeigeGrinbergNoCopy

open scoped BigOperators

namespace MMS.FG

variable {A X : Type*} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]

private theorem count_kind_as_card (f : X → Kind) (S : Finset X) (g : Kind) :
    (S.toList.map f).count g=(S.filter (fun x => f x=g)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hp := List.perm_iff_count.mp ((insert_toList_permutation a S ha).map f) g
    rw [hp,List.map_cons,List.count_cons,ih,Finset.filter_insert]
    by_cases h : f a=g
    · simp [h,Finset.card_insert_of_notMem (show a ∉ S.filter (fun x => f x=g) by simp [ha]),
        add_comm]
    · simp [h]

theorem complete_disjoint_family (hA : Nonempty A) (B : A → Finset X)
    (hDis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    ∃ C : A → Finset X, (∀ i, B i ⊆ C i) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ (∀ x, ∃ i, x ∈ C i) := by
  classical
  let i₀ : A := Classical.choice hA
  let unused := (Finset.univ : Finset X) \ (Finset.univ : Finset A).biUnion B
  let C (i : A) := if i=i₀ then B i ∪ unused else B i
  have hContains (i : A) (x : X) (hx : x ∈ B i) : x ∈ C i := by
    by_cases hi : i=i₀ <;> simp [C,hi,hx]
  have hNo (i : A) (x : X) (hx : x ∈ unused) : x ∉ B i := by
    intro h
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
  refine ⟨C,fun i x => hContains i x,?_,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    by_cases hi : i=i₀ <;> by_cases hj : j=i₀
    · exact hij (hi.trans hj.symm)
    · simp [C,hi,hj] at hx hy
      exact hx.elim (fun h => Finset.disjoint_left.mp (hDis hij) h hy) (fun h => hNo j x h hy)
    · simp [C,hi,hj] at hx hy
      exact hy.elim (fun h => Finset.disjoint_left.mp (hDis hij) hx h) (fun h => hNo i x h hx)
    · exact Finset.disjoint_left.mp (hDis hij) (by simpa [C,hi] using hx) (by simpa [C,hj] using hy)
  · intro x
    by_cases hx : x ∈ (Finset.univ : Finset A).biUnion B
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      exact ⟨i,hContains i x hi⟩
    · exact ⟨i₀,by simp [C,unused,hx]⟩

theorem original_finite (ell b Δ : ℕ) (he : 1≤ell)
    (hb₁ : 2^(ell-1)<b) (hb₂ : b≤2^ell) :
    Finite (Original ell b Δ) := by
  classical
  obtain ⟨f,_⟩ := exact_labelled_supply ell b Δ (completeSolo ell b Δ false).flatten
    (completeSolo_inventory ell b Δ false he hb₁ hb₂)
  exact Finite.of_injective f.symm f.symm.injective

private theorem original_fibre_card (ell b Δ : ℕ) [Fintype (Original ell b Δ)] (g : Kind) :
    ((Finset.univ : Finset (Original ell b Δ)).filter (fun x => x.1=g)).card=
      supply ell b Δ g := by
  classical
  let e : {x : Original ell b Δ // x.1=g} ≃ Fin (supply ell b Δ g) :=
    ⟨fun x => x.property ▸ x.val.2,fun i => ⟨⟨g,i⟩,rfl⟩,by
      rintro ⟨⟨k,i⟩,rfl⟩
      rfl,fun _ => rfl⟩
  have h := Fintype.card_congr e
  simpa [Fintype.card_subtype] using h

/-- Any disjoint allocation reaching the individual MMS targets
requires at least 3b−2 recipients of one group, even with unused
original goods and with the full-share singleton padding. -/
theorem disjoint_original_group_requirement (ell b Δ : ℕ) (he : 1≤ell)
    (hb₁ : 2^(ell-1)<b) (hb₂ : b≤2^ell) (hPop : Fintype.card A=4*b-2+Δ)
    (group : A → Bool) (B : A → Finset (Original ell b Δ))
    (hDis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hVal : ∀ i, share ell ≤ ∑ x ∈ B i, value ell (group i) x.1) :
    ∃ τ : Bool, 3*b-2 ≤ ((Finset.univ : Finset A).filter (fun i => group i=τ)).card := by
  classical
  letI := original_finite ell b Δ he hb₁ hb₂
  letI : Fintype (Original ell b Δ) := Fintype.ofFinite _
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by have : 0<2^(ell-1) := by positivity; omega)
  obtain ⟨C,hSub,hDisC,hFull⟩ := complete_disjoint_family hA B hDis
  have hInv (g : Kind) : (∑ i : A, ((C i).toList.map Sigma.fst).count g)=supply ell b Δ g := by
    simp_rw [count_kind_as_card]
    have hd : (↑(Finset.univ : Finset A) : Set A).PairwiseDisjoint
        (fun i => (C i).filter (fun x => x.1=g)) := by
      intro i _ j _ hne
      exact (hDisC hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_biUnion hd]
    have hu : ((Finset.univ : Finset A).biUnion (fun i => (C i).filter (fun x => x.1=g))) =
        (Finset.univ : Finset (Original ell b Δ)).filter (fun x => x.1=g) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
      · intro hx
        obtain ⟨i,hi⟩ := hFull x
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hi,(Finset.mem_filter.mp hx).2⟩⟩
    rw [hu,original_fibre_card]
  refine qualifying_original_population ell b Δ he hb₁ hb₂ hPop
    (fun i => (C i).toList) group hInv (fun i => ?_)
  have hSum : ∑ x ∈ B i, value ell (group i) x.1 ≤ ∑ x ∈ C i, value ell (group i) x.1 :=
    Finset.sum_le_sum_of_subset_of_nonneg (hSub i) (fun x _ _ =>
      original_value_nonnegative ell b Δ (group i) x)
  have hFinal := (hVal i).trans hSum
  simpa [bundleValue,List.map_map,Function.comp_def] using hFinal

/-- The manuscript recipient-pool obstruction is exact for the
power family and is independent of how the recipients are chosen. -/
theorem no_copy_with_group_caps (ell b Δ : ℕ) (he : 1≤ell)
    (hb₁ : 2^(ell-1)<b) (hb₂ : b≤2^ell) (hPop : Fintype.card A=4*b-2+Δ)
    (group : A → Bool)
    (hCaps : ∀ τ, ((Finset.univ : Finset A).filter (fun i => group i=τ)).card ≤ 3*b-3) :
    ¬ ∃ B : A → Finset (Original ell b Δ),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, share ell ≤ ∑ x ∈ B i, value ell (group i) x.1 := by
  rintro ⟨B,hD,hV⟩
  obtain ⟨τ,hτ⟩ := disjoint_original_group_requirement ell b Δ he hb₁ hb₂ hPop group B hD hV
  have hC := hCaps τ
  have : 0 < (2:ℕ)^(ell-1) := by positivity
  omega

/-- The two exactly balanced families admit no original
allocation attaining the common MMS for every recipient. -/
theorem balanced_no_copy (ell b Δ : ℕ) (he : 1≤ell)
    (hb₁ : 2^(ell-1)<b) (hb₂ : b≤2^ell) (hPop : Fintype.card A=4*b-2+Δ)
    (hFamily : Δ=0 ∨ 4≤b ∧ Δ≤3)
    (group : A → Bool)
    (hBalance : ∀ τ, ((Finset.univ : Finset A).filter (fun i => group i=τ)).card ≤
      ((Finset.univ : Finset A).filter (fun i => group i= !τ)).card+1) :
    ¬ ∃ B : A → Finset (Original ell b Δ),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, share ell ≤ ∑ x ∈ B i, value ell (group i) x.1 := by
  classical
  apply no_copy_with_group_caps ell b Δ he hb₁ hb₂ hPop group
  intro τ
  let L := (Finset.univ : Finset A).filter (fun i => group i=τ)
  let R := (Finset.univ : Finset A).filter (fun i => group i= !τ)
  have hUnion : L ∪ R=Finset.univ := by
    ext i
    cases τ <;> cases h : group i <;> simp [L,R,h]
  have hD : Disjoint L R := Finset.disjoint_left.mpr (by
    intro i hi hj
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    cases τ <;> simp_all)
  have hCard := Finset.card_union_of_disjoint hD
  rw [hUnion,Finset.card_univ,hPop] at hCard
  have hB := hBalance τ
  change L.card ≤ R.card+1 at hB
  change L.card ≤ 3*b-3
  have : 0<(2:ℕ)^(ell-1) := by positivity
  rcases hFamily with h | h <;> omega

end MMS.FG
