import P1_PrescribedSubsets.Proofs.CompletionMask

namespace BasisExchange.P1.BinaryTypes

open Set Submodule
open scoped BigOperators Classical

noncomputable section

variable {E : Type} [Fintype E] {X : Set E}

private theorem first_type_of_chain {n : ℕ} {P : Set E} {D : Set (Pair X)}
    (h : Chain X n P D) (hn : 0 < n) :
    ∃ t ∈ D, ∃ x : X, t.1 x ≠ 0 ∧ t.2 x ≠ 0 := by
  induction h with
  | start => omega
  | @step n P D x t h hx hp ht hl ih =>
      cases n with
      | zero =>
        cases h
        have hlegal : Legal ({x} : Set E) {t} := by simpa using hl
        exact ⟨t,mem_insert _ _,⟨x,hx⟩,(singleton_legal_iff hx t).mp hlegal⟩
      | succ n =>
        obtain ⟨u,hu,y,hy⟩ := ih (by omega)
        exact ⟨u,mem_insert_of_mem _ hu,y,hy⟩

private theorem final_legal {n : ℕ} {P : Set E} {D : Set (Pair X)}
    (h : Chain X (n+1) P D) : Legal P D := by
  cases h
  exact ‹Legal _ _›

private theorem indep_restricted_count {D : Set (Pair X)} (f : D → X → F)
    (S : Submodule F (X → F)) (hf : LinearIndependent F f) :
    Fintype.card {i : D // f i ∈ S} ≤ Module.finrank F S := by
  let A := {i : D // f i ∈ S}
  let g : A → S := fun i => ⟨f i.val,i.property⟩
  have hg' : LinearIndependent F (f ∘ (Subtype.val : A → D)) :=
    hf.comp _ Subtype.val_injective
  have hg : LinearIndependent F g := by
    rw [Fintype.linearIndependent_iff] at hg' ⊢
    intro c hc i
    apply hg' c _ i
    have hh := congrArg S.subtype hc
    rw [map_sum] at hh
    simpa only [map_smul,map_zero,g,Function.comp_apply] using hh
  exact hg.fintype_card_le_finrank

/-- A legal first step contributes to both planes. A legal full step
would contain at most two types from each plane, so this overlap is
impossible for a chain of length four. -/
theorem no_chain_of_fits (D : Set (Pair X)) (P Q : Submodule F (X → F))
    (hp : Module.finrank F P = 2) (hq : Module.finrank F Q = 2)
    (ht : fits D P Q) :
    ¬ Chain X 4 X D := by
  intro h
  obtain ⟨t,htD,x,hx,hx'⟩ := first_type_of_chain h (by decide)
  obtain ⟨htp,htq⟩ := (ht t htD).2 x hx hx'
  let L := (Finset.univ : Finset ↥D).filter fun u => u.val.1 ∈ P
  let R := (Finset.univ : Finset ↥D).filter fun u => u.val.2 ∈ Q
  obtain ⟨_,_,hi,hj⟩ := final_legal h
  have hli : LinearIndependent F (fun u : D => u.val.1) := hi
  have hri : LinearIndependent F (fun u : D => u.val.2) := hj
  have hc (p : ↥D → Prop) [DecidablePred p] :
      ((Finset.univ : Finset ↥D).filter p).card = Fintype.card {u : ↥D // p u} := by
    let S := (Finset.univ : Finset ↥D).filter p
    let e : ↥S ≃ {u : ↥D // p u} :=
      ⟨fun u => ⟨u.val,(Finset.mem_filter.mp u.property).2⟩,
        fun u => ⟨u.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u.property⟩⟩,
        fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩
    exact (Fintype.card_coe S).symm.trans (Fintype.card_congr e)
  have hleft : L.card ≤ 2 := by
    rw [L,hc,← hp]
    exact indep_restricted_count _ P hli
  have hright : R.card ≤ 2 := by
    rw [R,hc,← hq]
    exact indep_restricted_count _ Q hri
  have hcover : L ∪ R = Finset.univ := by
    ext u
    simp only [L,R,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact (ht u.val u.property).1
  have hcommon : (L ∩ R).Nonempty := ⟨⟨t,htD⟩,by simp [L,R,htp,htq]⟩
  obtain ⟨C,T,_,hT,hf⟩ := chain_has_finite_history h
  have hcard : Fintype.card D = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,← hT,Set.ncard_coe_finset]
    exact (finiteChain_card hf).2
  have hsum := Finset.card_union_add_card_inter L R
  rw [hcover,Finset.card_univ,hcard] at hsum
  have hpos := Finset.card_pos.mpr hcommon
  omega

namespace FiveTrades

variable [Fintype X] [DecidableEq (Pair X)]

theorem template_is_candidate (a : Fin 4 ≃ X) :
    candidate (↑(templateSet a) : Set (Pair X)) := by
  let tr (p : Type4) : Pair X := (p.1 ∘ a.symm,p.2 ∘ a.symm)
  have hn (p : Type4) (hp : p ∈ template) : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    exact (show ∀ p ∈ template, p.1 ≠ 0 ∧ p.2 ≠ 0 by decide) p hp
  have ht : fits (↑(templateSet a) : Set (Pair X)) (leftPlane a) (rightPlane a) := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have hh := template_plane_condition a hu
    refine ⟨hh.1,fun j h₁ h₂ => hh.2 (a.symm j) h₁ h₂⟩
  refine ⟨?_,?_ ,fun D hD => no_chain_of_fits D (leftPlane a) (rightPlane a)
    (leftPlane_dim a) (rightPlane_dim a) (fun p hp => ht p (hD hp))⟩
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    change (tr u).1 ≠ 0 ∧ (tr u).2 ≠ 0
    exact ⟨fun hz => (hn u hu).1 (funext fun i => by simpa [tr] using congrFun hz (a i)),
      fun hz => (hn u hu).2 (funext fun i => by simpa [tr] using congrFun hz (a i))⟩
  · let L : Entries →ₗ[F] (X × X → F) :=
      LinearMap.pi fun k => LinearMap.proj (a.symm k.1,a.symm k.2)
    have hI : L identity = delta X := by
      funext k
      simp [L, identity,delta,a.symm.injective.eq_iff]
    rw [← hI,← affineCoeffs_sum (0 : Fin 7 → F),templateSum,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    apply subset_span
    refine ⟨tr (templateAt i),?_ ,rfl⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨templateAt i,List.getElem_mem _,rfl⟩)

def templateSmallGraph : FiniteFamily CoordinateSet :=
  (((templatePlacements canonicalCoordinates).map templateSet).toFinset).biUnion
    (fun T => T.powersetCard 1 ∪ T.powersetCard 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem recordedGraph_from_templates : recordedGraph = templateSmallGraph := by
  decide +kernel

/-- Every recorded vertex and edge survives every sound deletion
run, because it belongs to a genuine spanning, chain-free template. -/
theorem recordedGraph_survives {R : FiniteFamily CoordinateSet}
    (hr : Run CoordinateSet (asFamily R)) :
    recordedGraph ⊆ R := by
  rw [recordedGraph_from_templates]
  intro S hS
  obtain ⟨T,hT,h⟩ := Finset.mem_biUnion.mp hS
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hT)
  have hb := deletion_sound (template_is_candidate a) hr
  have hs : S ⊆ templateSet a ∧ 0 < S.card ∧ S.card ≤ 3 := by
    rcases Finset.mem_union.mp h with h | h
    all_goals
      obtain ⟨hh,hc⟩ := Finset.mem_powersetCard.mp h
      exact ⟨hh,by omega,by omega⟩
  obtain ⟨T',hT',he⟩ := hb (↑S : Set CanonicalType) (Finset.coe_subset.mpr hs.1)
    (by simpa [Finset.card_pos] using hs.2.1) (by simpa using hs.2.2)
  exact (Finset.coe_injective he) ▸ hT'

theorem recordedGraph_survives_replay (k : ℕ) : recordedGraph ⊆ manuscriptFamily k :=
  recordedGraph_survives (manuscriptRounds_run replayCoordinates nonzeroUniverse nonzeroUniverse_coe k)

end FiveTrades
end
end BasisExchange.P1.BinaryTypes
