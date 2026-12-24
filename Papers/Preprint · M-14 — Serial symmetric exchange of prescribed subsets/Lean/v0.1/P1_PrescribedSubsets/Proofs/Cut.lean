import P1_PrescribedSubsets.Proofs.Core

/-! The finite common-base obstruction in Lemma 3.2. We force d on the
first side of a partition with the dual of the second restriction. -/
namespace BasisExchange.P1.Cut
open Set Matroid Triples Partition
variable {E : Type} {M N : Matroid E} {B Y L R : Set E} {d : E}
set_option maxHeartbeats 3000000

def Blocked (M N : Matroid E) (B : Set E) (d : E) : Prop :=
  ∀ Z ⊆ B, M.IsBase Z → N.IsBase Z → d ∉ Z

theorem obstruction (hf : B.Finite) (_hBM : B ⊆ M.E) (hBN : B ⊆ N.E)
    (hy : Y ⊆ B) (hm : M.IsBase Y) (hn : N.IsBase Y)
    (hd : d ∈ B) (hi : M.Indep {d}) (hex : Blocked M N B d) :
    ∃ L ⊆ B \ {d}, rank M (insert d L) + rank N (B \ L) ≤ Y.ncard := by
  classical
  let D := (N ↾ B)✶
  have hs := hn.spanning_of_superset hy hBN
  have hnf : ¬ Feasible (M ／ {d}) D (B \ {d}) := by
    intro fe
    obtain ⟨I,J,hij,hu,hI,hJ⟩ := partition_of_feasible hf.diff fe
    obtain ⟨Z,hZ,hj⟩ := (dual_indep_iff_exists').1 hJ |>.2
    obtain ⟨hz,hzb⟩ := hs.isBase_restrict_iff.mp hZ
    have hz' : Z ⊆ I ∪ {d} := by
      intro z hz'
      by_cases ze : z = d
      · exact Or.inr ze
      have hh : z ∈ I ∪ J := hu.symm ▸ (show z ∈ B \ {d} from ⟨hzb hz',ze⟩)
      exact Or.inl (hh.resolve_right (disjoint_left.mp hj.symm hz'))
    have hmi := (hi.isBasis_self.contract_indep_iff.mp hI).1
    have hmf := hf.subset hy
    have hle := indep_card_le_base hmi hm hmf
    have he := eq_of_subset_of_ncard_le hz' (hle.trans_eq (hn.ncard_eq_ncard_of_isBase hz))
      (hf.subset (union_subset (fun _ hx => (show _ ∈ B \ {d} from hu ▸ Or.inl hx).1) (singleton_subset_iff.mpr hd)))
    rw [← he] at hmi
    exact hex Z hzb (isBase_of_indep_card_eq hmi hm hmf (hz.ncard_eq_ncard_of_isBase hn)) hz
      (by rw [he]; simp)
  unfold Feasible at hnf
  push_neg at hnf
  obtain ⟨L,hl,hlt⟩ := hnf
  have hlB := hl.trans (diff_subset : B \ {d} ⊆ B)
  have hlf := hf.subset hlB
  have hdis : Disjoint L ({d} : Set E) := disjoint_of_subset_left hl disjoint_sdiff_left
  obtain ⟨I,hi'⟩ := N.exists_isBasis' (B \ L)
  obtain ⟨Z,hz,hiz⟩ := hi'.indep.subset_isBasis_of_subset
    (hi'.subset.trans (diff_subset : B \ L ⊆ B)) hBN
  have hzr : (N ↾ B).IsBase Z := by rwa [isBase_restrict_iff]
  have hzz := (hs.isBase_restrict_iff.mp hzr).1
  have hco : D.Indep (L \ Z) :=
    dual_indep_iff_exists'.mpr ⟨diff_subset.trans hlB,Z,hzr,disjoint_sdiff_left⟩
  have hle := indep_card_le_rank hco diff_subset hlf
  have hcut := rank_contract_add M hlf (finite_singleton d) hdis
  rw [rank_indep hi,ncard_singleton,union_singleton] at hcut
  have hI : Z \ L = I := by
    rw [← hi'.inter_eq_of_subset_indep hiz hz.indep]
    exact Set.ext fun _ => ⟨fun h => ⟨h.1,hz.subset h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hc := ncard_inter_add_ncard_diff_eq_ncard Z L (hf.subset hz.subset)
  have hc' := ncard_inter_add_ncard_diff_eq_ncard L Z hlf
  rw [inter_comm] at hc'
  rw [hI,hzz.ncard_eq_ncard_of_isBase hn] at hc
  refine ⟨L,hl,?_⟩
  rw [rank_basis hi']
  omega

/-- Each endpoint splits into bases for the two indicated sets, including d
in the spanned sets on *both* sides. -/
structure Split (M N : Matroid E) (B : Set E) (d : E) (L R : Set E) : Prop where
  left : L ⊆ B \ {d}
  right : R ⊆ B \ {d}
  disj : Disjoint L R
  union_eq : L ∪ R = B \ {d}
  quota : ∀ Z ⊆ B, M.IsBase Z → N.IsBase Z →
    M.IsBasis (Z ∩ L) (insert d L) ∧ N.IsBasis (Z ∩ R) (insert d R)

theorem Split.flip (h : Split M N B d L R) : Split N M B d R L :=
  ⟨h.right,h.left,h.disj.symm,by rw [union_comm,h.union_eq],
    fun Z hz hn hm => (h.quota Z hz hm hn).symm⟩

theorem tight_partition (hf : B.Finite) (hBM : B ⊆ M.E) (hBN : B ⊆ N.E)
    (hy : Y ⊆ B) (hm : M.IsBase Y) (hn : N.IsBase Y)
    (hd : d ∈ B) (hi : M.Indep {d}) (hex : Blocked M N B d) :
    ∃ L R, Split M N B d L R := by
  obtain ⟨L,hL,hcut⟩ := obstruction hf hBM hBN hy hm hn hd hi hex
  let R := (B \ L) \ {d}
  have hr : R ⊆ B \ {d} := fun _ h => ⟨h.1.1,h.2⟩
  have hu : L ∪ R = B \ {d} := by
    refine Subset.antisymm (union_subset hL hr) ?_
    intro x hx
    by_cases h : x ∈ L
    · exact Or.inl h
    · exact Or.inr ⟨⟨hx.1,h⟩,hx.2⟩
  have hdis : Disjoint L R := disjoint_left.mpr fun _ hl hr => hr.1.2 hl
  have he : B \ L = insert d R := by
    have hdl : d ∉ L := fun hl => (hL hl).2 rfl
    unfold R; rw [insert_diff_singleton,insert_eq_of_mem (show d ∈ B \ L from ⟨hd,hdl⟩)]
  rw [he] at hcut
  refine ⟨L,R,hL,hr,hdis,hu,?_⟩
  intro Z hz hmz hnz
  have hdZ := hex Z hz hmz hnz
  have hzl : Z ∩ L ⊆ insert d L := inter_subset_right.trans (subset_insert _ _)
  have hzr : Z ∩ R ⊆ insert d R := inter_subset_right.trans (subset_insert _ _)
  have hfL := (hf.subset (hL.trans diff_subset)).insert d
  have hfR := (hf.subset (hr.trans diff_subset)).insert d
  have hiL := hmz.indep.subset (inter_subset_left : Z ∩ L ⊆ Z)
  have hiR := hnz.indep.subset (inter_subset_left : Z ∩ R ⊆ Z)
  have ha := indep_card_le_rank hiL hzl hfL
  have hb := indep_card_le_rank hiR hzr hfR
  have hc := ncard_union_eq (hdis.mono (inter_subset_right : Z ∩ L ⊆ L)
    (inter_subset_right : Z ∩ R ⊆ R)) ((hf.subset hz).subset inter_subset_left)
    ((hf.subset hz).subset inter_subset_left)
  rw [← inter_union_distrib_left,hu,inter_eq_self_of_subset_left
    (show Z ⊆ B \ {d} from fun x h => ⟨hz h, fun (e : x = d) => hdZ (e ▸ h)⟩),hmz.ncard_eq_ncard_of_isBase hm] at hc
  exact ⟨(basis_of_card_eq_rank hiL hzl hfL (by omega)).isBasis
    (insert_subset (hBM hd) ((hL.trans diff_subset).trans hBM)),
    (basis_of_card_eq_rank hiR hzr hfR (by omega)).isBasis
    (insert_subset (hBN hd) ((hr.trans diff_subset).trans hBN))⟩
end BasisExchange.P1.Cut
