import P1_PrescribedSubsets.Proofs.Separation
/-! An equivalent tight-set description convenient for the trace proof.
It keeps the common labels in B. -/
namespace BasisExchange.P1.Cut
open Set Matroid Triples Partition Serial
variable {E : Type} {M : Matroid E} {A X B Y L : Set E} {d x : E}
set_option maxHeartbeats 1500000

theorem partition_good (ha : M.IsBase A) (hb : M.IsBase B) (hf : A.Finite)
    (hx : X ⊆ A \ B) {I J : Set E} (hd : Disjoint I J) (hu : I ∪ J = B)
    (hi : (M ／ (A \ X)).Indep I) (hj : (M ／ X).Indep J) :
    I ⊆ B \ A ∧ Good M A B X I := by
  have hib : I ⊆ B := hu ▸ subset_union_left
  have hjb : J ⊆ B := hu ▸ subset_union_right
  have hxa := hx.trans (diff_subset : A \ B ⊆ A)
  have hc := ha.indep.subset (diff_subset : A \ X ⊆ A)
  obtain ⟨hl,hil⟩ := hc.isBasis_self.contract_indep_iff.mp hi
  obtain ⟨hr,hjr⟩ := (ha.indep.subset hxa).isBasis_self.contract_indep_iff.mp hj
  have hfb := ha.finite_of_finite hf hb
  have hfi := hfb.subset hib
  have hfj := hfb.subset hjb
  have h1 := ncard_union_eq hil.symm hfi hf.diff
  have h2 := ncard_union_eq hjr.symm hfj (hf.subset hxa)
  have h3 := ncard_union_eq hd hfi hfj
  rw [hu,hb.ncard_eq_ncard_of_isBase ha] at h3
  have h4 := ncard_diff_add_ncard_of_subset hxa hf
  have h5 := indep_card_le_base hl ha hf
  have h6 := indep_card_le_base hr ha hf
  have hJ : B \ I = J := by rw [← hu]; clear * - hd; tauto_set
  refine ⟨fun i h => ⟨hib h,fun hh => disjoint_left.mp hil.symm h
    ⟨hh,fun hix => (hx hix).2 (hib h)⟩⟩,?_,?_⟩
  · rw [union_comm]; exact isBase_of_indep_card_eq hl ha hf (by omega)
  · rw [hJ]; exact isBase_of_indep_card_eq hr ha hf (by omega)

theorem invariant_cut_at (ha : M.IsBase A) (hb : M.IsBase B) (hf : A.Finite)
    (hx : X ⊆ A \ B) (hy : Y ⊆ B \ A) (hg : Good M A B X Y)
    (hxx : x ∈ X) (hdb : d ∈ B \ A) (step : Good M A B {x} {d})
    (exclude_d : ∀ Z ⊆ B \ A, Good M A B X Z → d ∉ Z) :
    ∃ L ⊆ B \ {d}, 0 < (Y ∩ L).ncard ∧ (Y ∩ L).ncard < Y.ncard ∧
      insert d L ⊆ M.closure ((Y ∩ L) ∪ (A \ X)) ∧ L ⊆ M.closure ((L \ Y) ∪ X) := by
  classical
  let C := A \ X
  let U := M ／ C
  let V := M ／ X
  have hxa := hx.trans (diff_subset : A \ B ⊆ A)
  have hfb := ha.finite_of_finite hf hb
  have hc : M.Indep C := ha.indep.subset diff_subset
  have hcx : C ⊆ A \ {x} := fun _ h => ⟨h.1,fun e => h.2 (e.symm ▸ hxx)⟩
  have hi : U.Indep {d} := hc.isBasis_self.contract_indep_iff.mpr
    ⟨step.1.indep.subset (union_subset subset_union_right (hcx.trans subset_union_left)),
      disjoint_singleton_right.mpr fun h => hdb.2 h.1⟩
  have hnf : ¬ Feasible (U ／ {d}) V (B \ {d}) := by
    intro fe
    obtain ⟨I,J,hd,hu,hu',hv'⟩ := partition_of_feasible hfb.diff fe
    have hj : J ⊆ B \ {d} := hu ▸ subset_union_right
    have hdis : Disjoint (I ∪ {d}) J := disjoint_union_left.mpr
      ⟨hd,disjoint_singleton_left.mpr (fun h => (hj h).2 rfl)⟩
    have he : (I ∪ {d}) ∪ J = B := by
      rw [union_right_comm,hu,diff_union_of_subset (singleton_subset_iff.mpr hdb.1)]
    obtain ⟨his,hg'⟩ := partition_good ha hb hf hx hdis he
      (hi.isBasis_self.contract_indep_iff.mp hu').1 hv'
    exact exclude_d _ his hg' (Or.inr rfl)
  unfold Feasible at hnf
  push_neg at hnf
  obtain ⟨L,hl,hlt⟩ := hnf
  have hlB := hl.trans (diff_subset : B \ {d} ⊆ B)
  have hlf := hfb.subset hlB
  have hdis : Disjoint L ({d} : Set E) := disjoint_of_subset_left hl disjoint_sdiff_left
  have hcut := rank_contract_add U hlf (finite_singleton d) hdis
  rw [rank_indep hi,ncard_singleton,union_singleton] at hcut
  have hiy : U.Indep Y := hc.isBasis_self.contract_indep_iff.mpr
    ⟨by rw [union_comm]; exact hg.1.indep,disjoint_left.mpr (fun _ g h => (hy h).2 g.1)⟩
  have hij : V.Indep (B \ Y) := (ha.indep.subset hxa).isBasis_self.contract_indep_iff.mpr
    ⟨hg.2.indep,disjoint_left.mpr (fun _ g h => (hx g).2 h.1)⟩
  have h1 := hiy.subset (inter_subset_left : Y ∩ L ⊆ Y)
  have h2 := hij.subset (diff_subset_diff_left (t := Y) hlB : L \ Y ⊆ B \ Y)
  have hs : Y ∩ L ⊆ insert d L := inter_subset_right.trans (subset_insert _ _)
  have hu := indep_card_le_rank h1 hs (hlf.insert d)
  have hv := indep_card_le_rank h2 diff_subset hlf
  have hu' := indep_card_le_rank hi (singleton_subset_iff.mpr (mem_insert d L)) (hlf.insert d)
  rw [ncard_singleton] at hu'
  have hn := ncard_inter_add_ncard_diff_eq_ncard L Y hlf
  rw [inter_comm] at hn
  have b1 := basis_of_card_eq_rank h1 hs (hlf.insert d) (by omega)
  have b2 := basis_of_card_eq_rank h2 diff_subset hlf (by omega)
  have hlc : insert d L ⊆ M.closure ((Y ∩ L) ∪ C) := by
    intro a hat
    have ha' := hb.subset_ground (insert_subset hdb.1 hlB hat)
    by_cases hac : a ∈ C
    · exact M.mem_closure_of_mem' (Or.inr hac) ha'
    have hh : a ∈ U.closure (Y ∩ L) := by
      rw [b1.closure_eq_closure]
      exact U.mem_closure_of_mem' hat ⟨ha',hac⟩
    rw [show U = M ／ C from rfl,contract_closure_eq] at hh
    exact hh.1
  have hrc : L ⊆ M.closure ((L \ Y) ∪ X) := by
    intro a hat
    have hh : a ∈ V.closure (L \ Y) := by
      rw [b2.closure_eq_closure]
      exact V.mem_closure_of_mem' hat ⟨hb.subset_ground (hlB hat),fun h => (hx h).2 (hlB hat)⟩
    rw [show V = M ／ X from rfl,contract_closure_eq] at hh
    exact hh.1
  refine ⟨L,hl,by omega,?_,hlc,hrc⟩
  by_contra! hle
  have hyl := (eq_of_subset_of_ncard_le (inter_subset_left : Y ∩ L ⊆ Y) hle
    (hfb.subset (hy.trans diff_subset))).symm.subset.trans inter_subset_right
  have hYcard : Y.ncard = X.ncard := by
    have hcy : Disjoint C Y := disjoint_left.mpr fun _ h g => (hy g).2 h.1
    have hcard := ncard_union_eq hcy (hf.subset diff_subset) (hfb.subset (hy.trans diff_subset))
    rw [hg.1.ncard_eq_ncard_of_isBase ha] at hcard
    have hdiff := ncard_diff_add_ncard_of_subset hxa hf
    unfold C at hcard
    omega
  have hLX : Disjoint (L \ Y) X := disjoint_left.mpr fun _ h g => (hx g).2 (hlB h.1)
  have hcL := ncard_union_eq hLX hlf.diff (hf.subset hxa)
  have hdL := ncard_diff_add_ncard_of_subset hyl hlf
  have hiL : M.Indep ((L \ Y) ∪ X) := ((ha.indep.subset hxa).isBasis_self.contract_indep_iff.mp h2).1
  have hLx := hb.indep.subset hlB
  have heq : M.closure L = M.closure ((L \ Y) ∪ X) := by
    have hbas := hiL.isBasis_of_subset_of_subset_closure
      (subset_union_left : (L \ Y) ∪ X ⊆ ((L \ Y) ∪ X) ∪ L)
      (union_subset (M.subset_closure _ hiL.subset_ground) hrc)
    have hbas' := basis_of_card_eq_rank hLx (subset_union_right : L ⊆ ((L \ Y) ∪ X) ∪ L)
      ((hlf.diff.union (hf.subset hxa)).union hlf) (by rw [rank_basis hbas.isBasis']; omega)
    exact hbas'.closure_eq_closure.trans hbas.closure_eq_closure.symm
  have hxm : x ∈ M.closure L := by
    rw [heq]
    exact M.mem_closure_of_mem' (Or.inr hxx) (ha.subset_ground (hxa hxx))
  have hind := step.2.indep
  rw [union_singleton] at hind
  exact ((hb.indep.diff _).not_mem_closure_iff (ha.subset_ground (hxa hxx))).mpr
    ⟨hind,fun h => (hx hxx).2 h.1⟩ (M.closure_subset_closure hl hxm)

theorem invariant_cut (ha : M.IsBase A) (hb : M.IsBase B) (hf : A.Finite)
    (hx : X ⊆ A \ B) (hy : Y ⊆ B \ A) (hg : Good M A B X Y)
    (hxx : x ∈ X) (hdb : d ∈ B \ A) (step : Good M A B {x} {d})
    (sep : Separated M A B X) :
    ∃ L ⊆ B \ {d}, 0 < (Y ∩ L).ncard ∧ (Y ∩ L).ncard < Y.ncard ∧
      insert d L ⊆ M.closure ((Y ∩ L) ∪ (A \ X)) ∧ L ⊆ M.closure ((L \ Y) ∪ X) :=
  invariant_cut_at ha hb hf hx hy hg hxx hdb step
    (fun Z hz h hz' => sep Z hz h x hxx d hz' step)
end BasisExchange.P1.Cut
