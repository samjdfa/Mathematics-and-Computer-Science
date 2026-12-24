import MMS.FeigeGrinbergStock

open scoped BigOperators

namespace MMS.FG

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem insert_toList_permutation (a : A) (S : Finset A) (ha : a ∉ S) :
    (insert a S).toList.Perm (a::S.toList) := by
  classical
  have hn : (a::S.toList).Nodup := List.nodup_cons.mpr
    ⟨fun h => ha (Finset.mem_toList.mp h),S.nodup_toList⟩
  apply List.perm_iff_count.mpr
  intro g
  by_cases hg : g ∈ insert a S
  · have h₁ := List.count_pos_iff.mpr (Finset.mem_toList.mpr hg)
    have h₂ := List.count_pos_iff.mpr (show g ∈ a::S.toList by simpa using hg)
    have h₃ := List.nodup_iff_count_le_one.mp (insert a S).nodup_toList g
    have h₄ := List.nodup_iff_count_le_one.mp hn g
    omega
  · rw [List.count_eq_zero.mpr (fun h => hg (Finset.mem_toList.mp h)),
      List.count_eq_zero.mpr (show g ∉ a::S.toList by simpa using hg)]

theorem flat_count_toList (S : Finset A) (B : A → List Kind) (g : Kind) :
    (S.toList.flatMap B).count g = ∑ i ∈ S, (B i).count g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hPerm : (insert a S).toList.Perm (a::S.toList) :=
      insert_toList_permutation a S ha
    obtain hp := List.perm_iff_count.mp (hPerm.flatMap B) g
    rw [hp,List.flatMap_cons,List.count_append,ih,Finset.sum_insert ha]

theorem flattened_length_toList {T : Type*} (S : Finset A) (B : A → List T) :
    (S.toList.flatMap B).length = ∑ i ∈ S, (B i).length := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hPerm : (insert a S).toList.Perm (a::S.toList) :=
      insert_toList_permutation a S ha
    rw [(hPerm.flatMap B).length_eq,List.flatMap_cons,List.length_append,ih,Finset.sum_insert ha]

private theorem reference_entry_inventory (ell b : ℕ) (he : 1≤ell)
    (hb₁ : 2^(ell-1)<b) (hb₂ : b≤2^ell) (g : Kind) :
    ((FillerTriple.referenceEntries ell b false).flatMap FillerTriple.items).count g =
      supply ell b 0 g := by
  rw [List.flatMap_eq_flatten_map,FillerTriple.reference_items]
  exact solo_division_inventory ell b 0 false he hb₁ hb₂ g

private theorem reference_entry_count (ell b : ℕ) (he : 1≤ell)
    (hb₁ : 2^(ell-1)<b) (hb₂ : b≤2^ell) :
    (FillerTriple.referenceEntries ell b false).length = 4*b-2 := by
  have hLen := congrArg List.length (FillerTriple.reference_items ell b false)
  rw [List.length_map,soloDivision_length ell b 0 false he hb₁ hb₂,add_zero] at hLen
  exact hLen

private theorem reference_bundle_size (Q : List FillerTriple) :
    (Q.flatMap FillerTriple.items).length = 4*Q.length := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
    simp [List.flatMap_cons,List.length_append,FillerTriple.items,ih,Nat.mul_succ,add_comm]

private theorem reference_filler_count (Q : List FillerTriple)
    (h : ∀ a ∈ Q, filler a.head=true ∧ filler a.first=false ∧
      filler a.second=false ∧ filler a.third=false) :
    ((Q.flatMap FillerTriple.items).filter filler).length=Q.length := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
    obtain ⟨hf,h₁,h₂,h₃⟩ := h a (by simp)
    simp [List.flatMap_cons,List.filter_append,FillerTriple.items,hf,h₁,h₂,h₃,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),add_comm]

private theorem one_filler_extract (B : List Kind) (hLen : B.length=4)
    (hF : (B.filter filler).length=1)
    (hZ : ∀ g ∈ B, g ≠ Kind.zero) (hS : ∀ g ∈ B, g ≠ Kind.single) :
    ∃ a : FillerTriple, B.Perm a.items ∧ filler a.head=true ∧
      mainResidue a.first≠0 ∧ mainResidue a.second≠0 ∧ mainResidue a.third≠0 := by
  obtain ⟨f,hf⟩ := List.length_eq_one.mp hF
  have hf' : f ∈ B.filter filler := by rw [hf]; simp
  obtain ⟨hfB,hfF⟩ := List.mem_filter.mp hf'
  obtain ⟨P,Q,rfl⟩ := List.mem_iff_append.mp hfB
  have hPerm : (P++f::Q).Perm (f::(P++Q)) := List.perm_middle
  have hLen' : (P++Q).length=3 := by
    have hh := hPerm.length_eq
    simp only [List.length_cons] at hh
    omega
  generalize hTail : P++Q = R at hPerm hLen'
  obtain ⟨b,c,d,rfl⟩ : ∃ b c d, R=[b,c,d] := by
    cases R with
    | nil => simp at hLen'
    | cons b R =>
      cases R with
      | nil => simp at hLen'
      | cons c R =>
        cases R with
        | nil => simp at hLen'
        | cons d R =>
          have hEmpty : R.length=0 := by simp at hLen'; omega
          exact ⟨b,c,d,by rw [List.eq_nil_of_length_eq_zero hEmpty]⟩
  have hFil : ([f,b,c,d].filter filler).Perm [f] := by
    have h := hPerm.filter filler
    simpa [hf] using h.symm
  have hOther : ([b,c,d].filter filler).length=0 := by
    have hh := hFil.length_eq
    simp only [List.filter_cons,if_pos hfF,List.length_cons,List.length_nil] at hh
    omega
  have hNonFill (g : Kind) (hg : g ∈ [b,c,d]) : filler g=false := by
    cases h : filler g
    · rfl
    · have hmem := List.mem_filter.mpr ⟨hg,h⟩
      rw [List.eq_nil_of_length_eq_zero hOther] at hmem
      exact (List.not_mem_nil _ hmem).elim
  have hMain (g : Kind) (hg : g ∈ [b,c,d]) : mainResidue g≠0 := by
    have hg' := hPerm.mem_iff.mpr (List.mem_cons_of_mem f hg)
    exact (nonzero_residue_iff_not_filler g (hZ g hg') (hS g hg')).mpr (hNonFill g hg)
  exact ⟨⟨f,b,c,d⟩,hPerm,hfF,hMain b (by simp),hMain c (by simp),hMain d (by simp)⟩

/-- The ordinary inventory has exactly four goods per ordinary
recipient. The individual lower bound forces equality everywhere,
and the same counting argument forces exactly one filler per
recipient. Their classified triples then force one group to
contain at least 3b−2 agents. -/
theorem qualifying_core_division (ell b Δ : ℕ) (he : 1≤ell)
    (hb₁ : 2^(ell-1)<b) (hb₂ : b≤2^ell)
    (regular : Finset A) (hRegular : regular.card=4*b-2)
    (B : A → List (Original ell b Δ)) (group : A → Bool)
    (hInv : ∀ g, (∑ i ∈ regular, ((B i).map Sigma.fst).count g)=supply ell b 0 g)
    (hNZ : ∀ i ∈ regular, ∀ g ∈ B i, g.1 ≠ Kind.zero ∧ g.1 ≠ Kind.single)
    (hMass : ∀ i ∈ regular, bundleWeight ell ((B i).map Sigma.fst)=W ell)
    (hVal : ∀ i ∈ regular, share ell ≤ bundleValue ell (group i) ((B i).map Sigma.fst)) :
    ∃ τ : Bool, 3*b-2 ≤ ((Finset.univ : Finset A).filter (fun i => group i=τ)).card := by
  classical
  let K (i : A) := (B i).map Sigma.fst
  let Q := FillerTriple.referenceEntries ell b false
  have hPerm : (regular.toList.flatMap K).Perm (Q.flatMap FillerTriple.items) := by
    apply List.perm_iff_count.mpr
    intro g
    rw [flat_count_toList,hInv,reference_entry_inventory ell b he hb₁ hb₂]
  have hQ : Q.length=regular.card := by
    rw [hRegular,reference_entry_count ell b he hb₁ hb₂]
  have hTotal : ∑ i ∈ regular, (K i).length = 4*regular.card := by
    rw [← flattened_length_toList,hPerm.length_eq,reference_bundle_size,hQ]
  have hLower (i : A) (hi : i ∈ regular) : 4≤(K i).length := by
    simpa [K,bundleWeight,List.map_map,Function.comp_def] using
      minimum_weight_bundle_size ell b Δ (B i) (fun g hg => (hNZ i hi g hg).2)
        (by simpa [K,bundleWeight,List.map_map,Function.comp_def] using hMass i hi)
  have hExact (i : A) (hi : i ∈ regular) : (K i).length=4 := by
    have hSum : (∑ i ∈ regular, 4) = ∑ i ∈ regular, (K i).length := by
      rw [hTotal]
      simp [mul_comm]
    by_contra hn
    have hStrict := Finset.sum_lt_sum (fun j hj => hLower j hj)
      ⟨i,hi,show 4 < (K i).length by have := hLower i hi; omega⟩
    omega
  have hAtMost (i : A) (hi : i ∈ regular) : ((K i).filter filler).length ≤ 1 := by
    have hNo (g : Kind) (hg : g ∈ K i) : g ≠ Kind.zero ∧ g ≠ Kind.single := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      exact hNZ i hi a ha
    exact one_filler_at_most ell (K i) (hExact i hi)
      (fun g hg => (hNo g hg).1) (fun g hg => (hNo g hg).2) (hMass i hi)
  let P := regular.toList.map K
  have hFlat : P.flatten=regular.toList.flatMap K := by simp [P,List.flatMap_eq_flatten_map]
  have hFTotal : (P.flatten.filter filler).length=P.length := by
    rw [hFlat,(hPerm.filter filler).length_eq]
    have h := reference_filler_count Q (fun a ha => by
      obtain ⟨h₁,h₂,h₃,h₄,_⟩ := FillerTriple.reference_moment ell b false a ha
      exact ⟨h₁,h₂,h₃,h₄⟩)
    simpa [P,hQ] using h
  have hEach := one_filler_each P (by
    intro xs hxs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hxs
    exact hAtMost i (Finset.mem_toList.mp hi)) hFTotal
  have hExists (i : A) (hi : i ∈ regular) :
      ∃ a : FillerTriple, (K i).Perm a.items ∧ filler a.head=true ∧
        mainResidue a.first≠0 ∧ mainResidue a.second≠0 ∧ mainResidue a.third≠0 := by
    have hg (g : Kind) (hg : g ∈ K i) : g ≠ Kind.zero ∧ g ≠ Kind.single := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      exact hNZ i hi a ha
    exact one_filler_extract (K i) (hExact i hi)
      (hEach _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩))
      (fun g h => (hg g h).1) (fun g h => (hg g h).2)
  let C (i : A) : FillerTriple :=
    if hi : i ∈ regular then Classical.choose (hExists i hi)
    else FillerTriple.topEntry false
  have hC (i : A) (hi : i ∈ regular) :
      (K i).Perm (C i).items ∧ filler (C i).head=true ∧
        mainResidue (C i).first≠0 ∧ mainResidue (C i).second≠0 ∧ mainResidue (C i).third≠0 := by
    simpa [C,hi] using Classical.choose_spec (hExists i hi)
  have hMassC (i : A) (hi : i ∈ regular) : bundleWeight ell (C i).items=W ell := by
    have h := ((hC i hi).1.map (weight ell)).sum_eq
    exact h.symm.trans (hMass i hi)
  have hCount (g : Kind) : (∑ i ∈ regular, (C i).items.count g)=supply ell b 0 g := by
    rw [← hInv]
    exact Finset.sum_congr rfl (fun i hi => (List.perm_iff_count.mp (hC i hi).1 g).symm)
  let reps := regular.toList.map C
  have hRefPerm : (reps.flatMap FillerTriple.items).Perm (soloDivision ell b 0 false).flatten := by
    apply List.perm_iff_count.mpr
    intro g
    have hMap (xs : List A) :
        (xs.map C).flatMap FillerTriple.items = xs.flatMap (fun i => (C i).items) := by
      induction xs with
      | nil => rfl
      | cons i xs ih => simp [List.flatMap_cons,ih]
    rw [show reps.flatMap FillerTriple.items =
        regular.toList.flatMap (fun i => (C i).items) from hMap _]
    rw [flat_count_toList,hCount]
    exact (solo_division_inventory ell b 0 false he hb₁ hb₂ g).symm
  have hLevels := FillerTriple.qualifying_filler_levels ell b reps (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,hf,h₁,h₂,h₃⟩ := hC i (Finset.mem_toList.mp hi)
    exact ⟨hf,h₁,h₂,h₃,hMassC i (Finset.mem_toList.mp hi)⟩) hRefPerm
  exact FillerTriple.qualifying_classified_population ell b 0 he hb₁ regular C group hCount
    (fun i hi => by
      obtain ⟨hp,hf,h₁,h₂,h₃⟩ := hC i hi
      have hv := (hp.map (value ell (group i))).sum_eq
      exact ⟨hf,h₁,h₂,h₃,hMassC i hi,hLevels _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩),
        hv ▸ hVal i hi⟩)

end MMS.FG
