import P1_PrescribedSubsets.Proofs.Capacity
import P1_PrescribedSubsets.Proofs.Ordered

/-! Proposition 4.1 on the original matroid. -/
namespace BasisExchange.P1.Cut
open Set Matroid Triples Partition Serial
variable {E : Type} {M N : Matroid E} {A X B Y L R : Set E} {d : E}
set_option maxHeartbeats 1500000

/-- No element of any endpoint is a legal first partner. Equal cardinality
of an endpoint and X follows from the basis equations. -/
def Separated (M : Matroid E) (A B X : Set E) : Prop :=
  ∀ Y ⊆ B \ A, Good M A B X Y →
    ∀ x ∈ X, ∀ b ∈ Y, ¬ Good M A B {x} {b}

theorem no_order (ha : M.IsBase A) (hb : M.IsBase B)
    (hne : X.Nonempty) (sep : Separated M A B X) : ¬ OrderedExchange M A B X := by
  intro h
  obtain ⟨Y,hy⟩ := orders_path h
  rcases Obstruction.first_prefix hy with ⟨he,_⟩|⟨a,ha',b,hb',_,_,hh⟩
  · exact hne.ne_empty he
  · exact sep Y (path_subsets hy).2 (path_good ha hb hy) a ha' b hb' hh

theorem bound_of_split (h : Split M N B d L R) (link : Linked M N)
    (hg : M.E ⊆ X ∪ B) (hg' : N.E ⊆ X ∪ B) (hd : Disjoint X B)
    (hx : M.IsBase X) (hx' : N.IsBase X)
    (hy : Y ⊆ B) (hm : M.IsBase Y) (hn : N.IsBase Y)
    (hdi : M.Indep {d}) (hdj : N.Indep {d}) (hdB : d ∈ B) (hdY : d ∉ Y)
    (hf : B.Finite) (no : ∀ b ∈ Y, ¬ Possible M N X b) :
    4 ≤ X.ncard ∧ X.ncard + 3 ≤ B.ncard := by
  have no' : ∀ b ∈ Y, ¬ Possible N M X b := by
    rintro b hb ⟨x,hx,a,c⟩
    exact no b hb ⟨x,hx,c,a⟩
  have hl := spare h link hg hd hx hx' hy hm hn hdi hf no
  have hr := spare h.flip link.flip hg' hd hx' hx hy hn hm hdj hf no'
  have hp := (ncard_pos (hf.subset ((inter_subset_left : Y ∩ L ⊆ Y).trans hy))).mpr
    (positive_quota h hy hm hn hdi)
  have hq := (ncard_pos (hf.subset ((inter_subset_left : Y ∩ R ⊆ Y).trans hy))).mpr
    (positive_quota h.flip hy hn hm hdj)
  have nl : (Y ∩ L).ncard ≠ 1 := by
    intro he
    obtain ⟨b,hb,hb',_⟩ := rank_one_replacement h link hg hd hx hx' hy hm hn hdi hdB he
    exact no b hb.1 hb'
  have nr : (Y ∩ R).ncard ≠ 1 := by
    intro he
    obtain ⟨b,hb,hb',_⟩ := rank_one_replacement h.flip link.flip hg' hd hx' hx hy hn hm hdj hdB he
    exact no' b hb.1 hb'
  have hL := hf.subset (h.left.trans diff_subset)
  have hR := hf.subset (h.right.trans diff_subset)
  have hc := ncard_union_eq h.disj hL hR
  rw [h.union_eq,ncard_diff_singleton_of_mem hdB hf] at hc
  have hu := ncard_union_eq (h.disj.mono (inter_subset_right : Y ∩ L ⊆ L)
    (inter_subset_right : Y ∩ R ⊆ R)) (hL.subset inter_subset_right) (hR.subset inter_subset_right)
  have hsub : Y ⊆ B \ {d} := fun a ha => ⟨hy ha,fun (eq : a = d) => hdY (eq ▸ ha)⟩
  rw [← inter_union_distrib_left,h.union_eq,inter_eq_self_of_subset_left hsub,
    hm.ncard_eq_ncard_of_isBase hx] at hu
  omega

theorem bound_disjoint (ha : M.IsBase A) (hb : M.IsBase B) (hf : A.Finite)
    (hab : Disjoint A B) (hg : M.E = A ∪ B) (hx : X ⊆ A) (hne : X.Nonempty)
    (sep : Separated M A B X) : 4 ≤ X.ncard ∧ X.ncard + 3 ≤ B.ncard := by
  let C := A \ X
  let T := X ∪ B
  let U := M ／ C
  let V := (M ↾ T)✶
  have hc : M.Indep C := ha.indep.subset diff_subset
  have hT : T ⊆ M.E := union_subset (hx.trans ha.subset_ground) hb.subset_ground
  have hdis : Disjoint C T :=
    disjoint_union_right.mpr ⟨disjoint_sdiff_left,hab.mono_left diff_subset⟩
  have hxb := hab.mono_left hx
  have hsp := hb.spanning_of_superset (subset_union_right : B ⊆ T) hT
  have hu : U.E = T := by
    change M.E \ (A \ X) = X ∪ B
    rw [hg]
    clear * - hab hx
    tauto_set
  have hv : V.E = T := by simp [V]
  have conv (P Q : Set E) (hp : P ⊆ X) (hq : Q ⊆ B) :
      U.IsBase ((X \ P) ∪ Q) ∧ V.IsBase ((X \ P) ∪ Q) ↔ Good M A B P Q := by
    have hs : (X \ P) ∪ Q ⊆ T := union_subset_union diff_subset hq
    have e := common_bases_iff hc hT hdis hsp hs
    obtain ⟨e1,e2⟩ := prefix_state_equalities hx hp hq hxb
    unfold C T at e
    rw [e1,e2] at e
    exact e
  have endpoint (Z : Set E) (hz : Z ⊆ B) :
      U.IsBase Z ∧ V.IsBase Z ↔ Good M A B X Z := by
    simpa only [diff_self,empty_union] using conv X Z Subset.rfl hz
  have start : U.IsBase X ∧ V.IsBase X := by
    simpa only [diff_empty,union_empty] using (conv ∅ ∅ (empty_subset _) (empty_subset _)).mpr
      (by simpa [Good] using And.intro ha hb)
  have step (x b : E) (hxx : x ∈ X) (hbb : b ∈ B) :
      U.IsBase (insert b (X \ {x})) ∧ V.IsBase (insert b (X \ {x})) ↔ Good M A B {x} {b} := by
    simpa only [union_singleton] using conv {x} {b} (singleton_subset_iff.mpr hxx)
      (singleton_subset_iff.mpr hbb)
  obtain ⟨x,hxx⟩ := hne
  obtain ⟨d,hdb,hda,hdb'⟩ := symmetric_exchange ha hb
    (show x ∈ A \ B from ⟨hx hxx,disjoint_left.mp hxb hxx⟩)
  have hd : Good M A B {x} {d} := by simpa [Good] using And.intro hda hdb'
  have hdi := (step x d hxx hdb.1).mpr hd
  have hi := hdi.1.indep.subset (singleton_subset_iff.mpr (mem_insert d _))
  have hj := hdi.2.indep.subset (singleton_subset_iff.mpr (mem_insert d _))
  have hba : B ⊆ B \ A := fun _ h => ⟨h,disjoint_left.mp hab.symm h⟩
  have bl : Blocked U V B d := fun Z hz hm hn hdZ =>
    sep Z (hz.trans hba) ((endpoint Z hz).mp ⟨hm,hn⟩) x hxx d hdZ hd
  obtain ⟨Y,hy,_,h₁,h₂⟩ := multiple_exchange_disjoint ha hb hf hab hx
  obtain ⟨hm,hn⟩ := (endpoint Y hy).mpr ⟨h₁,h₂⟩
  have hbf := ha.finite_of_finite hf hb
  obtain ⟨L,R,hs⟩ := tight_partition hbf (hu.symm ▸ (subset_union_right : B ⊆ T))
    (hv.symm ▸ (subset_union_right : B ⊆ T)) hy hm hn hdb.1 hi bl
  apply bound_of_split hs (linked_reduction hT) hu.subset hv.subset hxb start.1 start.2
    hy hm hn hi hj hdb.1 (bl Y hy hm hn) hbf
  rintro b hby ⟨z,hz,hz'⟩
  exact sep Y (hy.trans hba) ⟨h₁,h₂⟩ z hz b hby ((step z b hz (hy hby)).mp hz')

/-- Proposition 4.1. No representability or disjointness assumption. -/
theorem rank_bound (ha : M.IsBase A) (hb : M.IsBase B) (hf : A.Finite)
    (hx : X ⊆ A \ B) (hne : X.Nonempty) (sep : Separated M A B X) :
    4 ≤ X.ncard ∧ X.ncard + 3 ≤ (A \ B).ncard := by
  obtain ⟨hu,hv⟩ := core_bases ha hb
  rw [hu.ncard_eq_ncard_of_isBase hv]
  apply bound_disjoint hu hv hf.diff (by exact disjoint_sdiff_left.mono_right diff_subset)
    (core_ground _ _ _) hx hne
  intro Y hy hh x hxx b hby hs
  have hY := hy.trans diff_subset
  have hq := singleton_subset_iff.mpr (hY hby)
  exact sep Y hY ⟨lift_left ha hb hx hh.1,lift_right ha hb hY hh.2⟩ x hxx b hby
    ⟨lift_left ha hb (singleton_subset_iff.mpr (hx hxx)) hs.1,lift_right ha hb hq hs.2⟩

end BasisExchange.P1.Cut
