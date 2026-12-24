import Saf.InducedDijoin

open scoped BigOperators
open Polynomial

namespace Saf

variable {V E G Q : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype E] [LinearOrder E] [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

theorem forest_card_rank (D : GainDigraph V E G) (J : Finset E)
    (h : SpanningForest D J) :
    J.card + componentsCard D J = Fintype.card V := by
  apply active_free_card D J J (fun _ h => h)
  rintro ⟨e,he⟩
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
  apply h e hm
  apply component_mono D _ ha
  intro a ha
  obtain ⟨hJ,hlt⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_erase.mpr ⟨hlt.ne.symm,hJ⟩

private theorem no_activity_of_induced (D : GainDigraph V E G) (J success : Finset E)
    (hF : SpanningForest D J)
    (hI : ∀ e, (componentSetoid D (↑J)).r (D.tail e) (D.head e) → e ∈ J) :
    ¬ (activeEdges D success J).Nonempty := by
  rintro ⟨e,he⟩
  have ha : activeEdge D J e := (Finset.mem_filter.mp he).2
  have hm := hI e (component_mono D (fun a ha => (Finset.mem_filter.mp ha).1) ha)
  apply hF e hm
  apply component_mono D _ ha
  intro a ha
  obtain ⟨hJ,hlt⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_erase.mpr ⟨hlt.ne.symm,hJ⟩

private theorem dijoin_toggle_allowed (D : GainDigraph V E G) (J : Finset E) (e : E)
    (he : activeEdge D J e) :
      Dijoin D (↑(toggleEdge J e)) ↔ Dijoin D (↑J) :=
  toggle_dijoin D J e he

noncomputable def dijoinNumber (D : GainDigraph V E G) : ℕ := by
  classical
  exact Nat.find (show ∃ n, ∃ J : Finset E, Dijoin D (↑J) ∧ J.card = n from by
    refine ⟨Fintype.card E,Finset.univ,?_,Finset.card_univ⟩
    intro U hu
    obtain ⟨e,he,ht⟩ := hu.1
    exact ⟨e,Finset.mem_univ _,he,ht⟩)

theorem dijoinNumber_spec (D : GainDigraph V E G) :
    ∃ J : Finset E, Dijoin D (↑J) ∧ J.card = dijoinNumber D :=
  Nat.find_spec _

theorem dijoinNumber_min (D : GainDigraph V E G) (J : Finset E) (hJ : Dijoin D (↑J)) :
    dijoinNumber D ≤ J.card := Nat.find_min' _ ⟨J,hJ,rfl⟩

noncomputable def negativeF (A : RightAction G Q) (D : GainDigraph V E G) : ℚ[X] :=
  normalizedNegative D (fun J => Dijoin D (↑J)) (successOn A D)

theorem dijoin_degree_data (D : GainDigraph V E G)
    (hloop : ∀ e, D.tail e ≠ D.head e)
    (hsimple : ∀ e f, D.tail e = D.tail f → D.head e = D.head f → e = f)
    (hanti : ∀ e f, D.tail e = D.head f → D.head e ≠ D.tail f)
    (J : Finset E) (hJ : Dijoin D (↑J)) (hm : J.card = dijoinNumber D) :
    SpanningForest D J ∧ componentsCard D J = Fintype.card V-1-dijoinNumber D+1 ∧
      ∀ success : Finset E, ¬ (activeEdges D success J).Nonempty := by
  have hmin (K : Finset E) (hK : Dijoin D (↑K)) : J.card ≤ K.card :=
    hm ▸ dijoinNumber_min D K hK
  have hf := minimum_dijoin_forest D J hJ hmin
  have hI e hc := minimum_dijoin_induced D J hJ hmin hloop hsimple hanti e hc
  have hc : 0 < componentsCard D J := Fintype.card_pos_iff.mpr
    ⟨Quotient.mk _ (Classical.choice ‹Nonempty V›)⟩
  have hr := forest_card_rank D J hf
  exact ⟨hf,by omega,fun success => no_activity_of_induced D J success hf hI⟩

/-- The leading coefficient and exact degree in the negative-variable
form of the normalized interior polynomial. -/
theorem dijoin_leading (A : RightAction G Q) (D : GainDigraph V E G)
    (hloop : ∀ e, D.tail e ≠ D.head e)
    (hsimple : ∀ e f, D.tail e = D.tail f → D.head e = D.head f → e = f)
    (hanti : ∀ e f, D.tail e = D.head f → D.head e ≠ D.tail f) :
    let b := Fintype.card V-1-dijoinNumber D
    (negativeF A D).natDegree = b ∧
      (negativeF A D).coeff b =
        (∑ J ∈ (Finset.univ : Finset E).powerset.filter
          (fun J => Dijoin D (↑J) ∧ J.card = dijoinNumber D),
          ((successfulSubsets (successOn A D) J).card : ℚ)) / (Fintype.card Q : ℚ)^(b+1) := by
  classical
  let b := Fintype.card V-1-dijoinNumber D
  let C := (Finset.univ : Finset E).powerset.filter
          (fun J => Dijoin D (↑J) ∧ J.card = dijoinNumber D)
  let w (J : Finset E) := ((successfulSubsets (successOn A D) J).card : ℚ)
  have hcoeff (i : ℕ) := normalized_coefficient D (fun J => Dijoin D (↑J))
    (successOn A D) (dijoin_toggle_allowed D) i
  obtain ⟨J,hJ,hm⟩ := dijoinNumber_spec D
  obtain ⟨hf,hcomp,_⟩ := dijoin_degree_data D hloop hsimple hanti J hJ hm
  have hn : dijoinNumber D+1 ≤ Fintype.card V := by
    have hr := forest_card_rank D J hf
    omega
  have htop : (negativeF A D).coeff b = (∑ K ∈ C, w K) / (Fintype.card Q : ℚ)^(b+1) := by
    rw [negativeF,hcoeff]
    have hfilter : (Finset.univ : Finset E).powerset.filter
        (fun K => Dijoin D (↑K) ∧ SpanningForest D K ∧ componentsCard D K = b+1) = C := by
      ext K
      simp only [C,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
      constructor
      · rintro ⟨hK,hforest,hc⟩
        have hr := forest_card_rank D K hforest
        exact ⟨hK,by dsimp [b] at hc; omega⟩
      · rintro ⟨hK,hc⟩
        exact ⟨hK,(dijoin_degree_data D hloop hsimple hanti K hK hc).1,
          (dijoin_degree_data D hloop hsimple hanti K hK hc).2.1⟩
    rw [hfilter]
    congr 1
    refine Finset.sum_congr rfl (fun K hK => ?_)
    obtain ⟨hD,hM⟩ := (Finset.mem_filter.mp hK).2
    have hno := (dijoin_degree_data D hloop hsimple hanti K hD hM).2.2
    have he : forestAssignments D (successOn A D) K = successfulSubsets (successOn A D) K := by
      ext f
      simp [forestAssignments,successfulSubsets,hno]
    rw [he]
  have hpos : 0 < (negativeF A D).coeff b := by
    rw [htop]
    have hMem : J ∈ C := Finset.mem_filter.mpr ⟨by simp, hJ,hm⟩
    have hbound := forest_success_count A D J hf
    have hp : 0 < (Fintype.card Q)^componentsCard D J := pow_pos Fintype.card_pos _
    have hwp : 0 < w J := by exact_mod_cast hp.trans_le hbound
    exact div_pos (hwp.trans_le (Finset.single_le_sum (fun a _ => by dsimp [w]; positivity) hMem))
      (by positivity)
  have hvanish (i : ℕ) (hi : b < i) : (negativeF A D).coeff i = 0 := by
    rw [negativeF,hcoeff]
    have he : (Finset.univ : Finset E).powerset.filter
        (fun K => Dijoin D (↑K) ∧ SpanningForest D K ∧ componentsCard D K = i+1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro K hK
      obtain ⟨hD,hF,hc⟩ := (Finset.mem_filter.mp hK).2
      have hR := forest_card_rank D K hF
      have hM := dijoinNumber_min D K hD
      dsimp [b] at hi
      omega
    rw [he,Finset.sum_empty,zero_div]
  have hnzero : negativeF A D ≠ 0 := by
    intro he
    rw [he,coeff_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hu : (negativeF A D).natDegree ≤ b := by
    by_contra H
    have hz := hvanish _ (lt_of_not_ge H)
    exact hnzero (leadingCoeff_eq_zero.mp hz)
  exact ⟨le_antisymm hu (le_natDegree_of_ne_zero hpos.ne'),htop⟩

end Saf
