import Mathlib.Data.Matroid.Rank.ENat
import Mathlib.Data.Matroid.Minor.Contract

/-! A finite two-matroid partition theorem. The proof uses induction on the
size of the set, splitting off a nonempty proper tight set when one exists.
For the other case, the strict inequalities permit contracting one element. -/
namespace BasisExchange.P1.Partition
open Set Matroid
variable {E : Type*}
set_option maxHeartbeats 4000000

/-- Natural-valued rank, used here only for finite sets. -/
noncomputable def rank (M : Matroid E) (S : Set E) : ℕ := (M.eRk S).toNat

theorem rank_basis {M : Matroid E} {I S : Set E} (h : M.IsBasis' I S) :
    rank M S = I.ncard := by
  rw [rank,h.eRk_eq_encard,ncard_def]

theorem rank_indep {M : Matroid E} {S : Set E} (h : M.Indep S) :
    rank M S = S.ncard :=
  rank_basis h.isBasis_self.isBasis'

theorem rank_empty (M : Matroid E) : rank M ∅ = 0 := by
  rw [rank, M.eRk_empty]; rfl

theorem rank_le_card (M : Matroid E) {S : Set E} (hf : S.Finite) :
    rank M S ≤ S.ncard :=
  ENat.toNat_le_toNat (M.eRk_le_encard S) hf.encard_lt_top.ne

theorem rank_mono (M : Matroid E) {S T : Set E} (hst : S ⊆ T) (ht : T.Finite) :
    rank M S ≤ rank M T :=
  ENat.toNat_le_toNat (M.eRk_mono hst) (M.eRk_lt_top_of_finite ht).ne

theorem indep_card_le_rank {M : Matroid E} {I S : Set E} (hI : M.Indep I)
    (hIS : I ⊆ S) (hS : S.Finite) :
    I.ncard ≤ rank M S := by
  rw [← rank_indep hI]; exact rank_mono M hIS hS

theorem basis_of_card_eq_rank {M : Matroid E} {I S : Set E} (hI : M.Indep I)
    (hIS : I ⊆ S) (hf : S.Finite) (hc : I.ncard = rank M S) :
    M.IsBasis' I S := by
  obtain ⟨J,hJ,hIJ⟩ := hI.subset_isBasis'_of_subset hIS
  have heq : I = J := eq_of_subset_of_ncard_le hIJ (by rw [← rank_basis hJ, ← hc]) (hf.subset hJ.subset)
  rwa [heq]

theorem indep_of_rank_eq_card {M : Matroid E} {S : Set E} (hf : S.Finite)
    (h : rank M S = S.ncard) : M.Indep S := by
  obtain ⟨I,hI⟩ := M.exists_isBasis' S
  have heq : I = S := eq_of_subset_of_ncard_le hI.subset (by rw [← rank_basis hI,h]) hf
  rw [← heq]; exact hI.indep

/-- Additive form of the contraction rank formula, without subtraction. -/
theorem rank_contract_add (M : Matroid E) {S T : Set E}
    (hs : S.Finite) (ht : T.Finite) (hd : Disjoint S T) :
    rank (M ／ T) S + rank M T = rank M (S ∪ T) := by
  obtain ⟨I,hI⟩ := M.exists_isBasis' T
  obtain ⟨J,hJ,hIJ⟩ := hI.indep.subset_isBasis'_of_subset (X := S ∪ T) (hI.subset.trans subset_union_right)
  have heq := hI.inter_eq_of_subset_indep hIJ hJ.indep
  have hU : (J \ T) ∪ I = J := by rw [← heq, diff_union_inter]
  have hK := hJ.contract_isBasis' hI (by rw [hU]; exact hJ.indep)
  have eq : (S ∪ T) \ T = S := by tauto_set
  rw [eq] at hK
  rw [rank_basis hK, rank_basis hI, rank_basis hJ, ← heq]
  rw [add_comm]; exact ncard_inter_add_ncard_diff_eq_ncard J T ((hs.union ht).subset hJ.subset)

/-- Finite submodularity, in natural-valued form. -/
theorem rank_submod (M : Matroid E) {S T : Set E} (hs : S.Finite) (ht : T.Finite) :
    rank M (S ∩ T) + rank M (S ∪ T) ≤ rank M S + rank M T := by
  have hnS := (M.eRk_lt_top_of_finite hs).ne
  have hnT := (M.eRk_lt_top_of_finite ht).ne
  have hsum : M.eRk S + M.eRk T ≠ ⊤ := by
    rw [← ENat.coe_toNat hnS, ← ENat.coe_toNat hnT, ← ENat.coe_add]; exact ENat.coe_ne_top _
  have h := ENat.toNat_le_toNat (M.eRk_submod S T) hsum
  rw [ENat.toNat_add (M.eRk_lt_top_of_finite (hs.subset inter_subset_left)).ne
      (M.eRk_lt_top_of_finite (hs.union ht)).ne, ENat.toNat_add hnS hnT] at h
  exact h


/-- The rank inequalities necessary for partition into two independent sets. -/
def Feasible (M N : Matroid E) (S : Set E) : Prop :=
  ∀ T ⊆ S, T.ncard ≤ rank M T + rank N T

/-- A disjoint partition of the indicated finite set into two independent sets. -/
def Partitioned (M N : Matroid E) (S : Set E) : Prop :=
  ∃ I J : Set E, Disjoint I J ∧ I ∪ J = S ∧ M.Indep I ∧ N.Indep J

theorem feasible_swap {M N : Matroid E} {S : Set E} (h : Feasible M N S) :
    Feasible N M S := by
  intro T hT; simpa [add_comm] using h T hT

theorem partitioned_swap {M N : Matroid E} {S : Set E} (h : Partitioned M N S) :
    Partitioned N M S := by
  obtain ⟨I,J,hd,hu,hi,hj⟩ := h
  exact ⟨J,I,hd.symm,by rw [union_comm,hu],hj,hi⟩

theorem partitioned_feasible {M N : Matroid E} {S : Set E} (hf : S.Finite)
    (h : Partitioned M N S) : Feasible M N S := by
  obtain ⟨I,J,hd,hu,hi,hj⟩ := h
  intro T ht
  have heq : (T ∩ I) ∪ (T ∩ J) = T := by rw [← inter_union_distrib_left,hu,inter_eq_self_of_subset_left ht]
  have hdis : Disjoint (T ∩ I) (T ∩ J) := hd.mono inter_subset_right inter_subset_right
  have hT := hf.subset ht
  have hc := ncard_union_eq hdis (hT.subset inter_subset_left) (hT.subset inter_subset_left)
  rw [heq] at hc
  rw [hc]
  exact add_le_add (indep_card_le_rank (hi.subset inter_subset_right) inter_subset_left hT)
    (indep_card_le_rank (hj.subset inter_subset_right) inter_subset_left hT)

/-- A tight subset inherits full rank in each part of any independent partition. -/
theorem tight_parts_bases {M N : Matroid E} {T I J : Set E}
    (hT : T.Finite) (hd : Disjoint I J) (hu : I ∪ J = T) (hi : M.Indep I)
    (hj : N.Indep J) (htight : T.ncard = rank M T + rank N T) :
    M.IsBasis' I T ∧ N.IsBasis' J T := by
  have hIT : I ⊆ T := hu ▸ subset_union_left
  have hJT : J ⊆ T := hu ▸ subset_union_right
  have h₁ := indep_card_le_rank hi hIT hT
  have h₂ := indep_card_le_rank hj hJT hT
  have hc := ncard_union_eq hd (hT.subset hIT) (hT.subset hJT)
  rw [hu] at hc
  exact ⟨basis_of_card_eq_rank hi hIT hT (by omega),
    basis_of_card_eq_rank hj hJT hT (by omega)⟩

/-- In the tight-set case, contracting the entire tight set
preserves the partition inequalities on the remaining ground. -/
theorem tight_contract_feasible {M N : Matroid E} {S T : Set E}
    (hS : S.Finite) (hTS : T ⊆ S) (h : Feasible M N S)
    (htight : T.ncard = rank M T + rank N T) :
    Feasible (M ／ T) (N ／ T) (S \ T) := by
  intro U hu
  have hU := hS.subset (hu.trans diff_subset)
  have hT := hS.subset hTS
  have hd : Disjoint U T := disjoint_of_subset_left hu disjoint_sdiff_left
  have hUT : U ∪ T ⊆ S := union_subset (hu.trans diff_subset) hTS
  have hc := ncard_union_eq hd hU hT
  have he := h (U ∪ T) hUT
  rw [hc, ← rank_contract_add M hU hT hd, ← rank_contract_add N hU hT hd] at he
  omega

/-- In the absence of proper nonempty tight sets, one independent
singleton can be contracted in one matroid. -/
theorem singleton_contract_feasible {M N : Matroid E} {S : Set E} {e : E}
    (hS : S.Finite) (he : e ∈ S) (hi : M.Indep {e})
    (strict : ∀ U ⊂ S, U.Nonempty → U.ncard < rank M U + rank N U) :
    Feasible (M ／ {e}) N (S \ {e}) := by
  intro U hu
  by_cases hem : U = ∅
  · subst U; simp [rank_empty]
  have hU := hS.subset (hu.trans diff_subset)
  have hd : Disjoint U ({e} : Set E) := disjoint_of_subset_left hu disjoint_sdiff_left
  have hne : e ∉ U := fun h => (hu h).2 (by simp)
  have hss : U ⊂ S := ⟨hu.trans diff_subset,fun h => hne (h he)⟩
  have hstrict := strict U hss (nonempty_iff_ne_empty.mpr hem)
  have hm := rank_mono M (subset_union_left : U ⊆ U ∪ {e}) (hU.union (finite_singleton e))
  rw [← rank_contract_add M hU (finite_singleton e) hd,rank_indep hi,ncard_singleton] at hm
  omega

/-- Joining two partitions, one of a tight subset and one of its
complement in the contracted matroids. -/
theorem join_tight_partitions {M N : Matroid E} {S T : Set E}
    (hS : S.Finite) (hTS : T ⊆ S)
    (htight : T.ncard = rank M T + rank N T)
    (h₁ : Partitioned M N T)
    (h₂ : Partitioned (M ／ T) (N ／ T) (S \ T)) :
    Partitioned M N S := by
  obtain ⟨I,J,hij,hut,hi,hj⟩ := h₁
  obtain ⟨K,L,hkl,hus,hk,hl⟩ := h₂
  obtain ⟨hiB,hjB⟩ := tight_parts_bases (hS.subset hTS) hij hut hi hj htight
  have hIT : I ⊆ T := hut ▸ subset_union_left
  have hJT : J ⊆ T := hut ▸ subset_union_right
  have hKS : K ⊆ S \ T := hus ▸ subset_union_left
  have hLS : L ⊆ S \ T := hus ▸ subset_union_right
  have hik := (hiB.contract_indep_iff.mp hk).1
  have hjl := (hjB.contract_indep_iff.mp hl).1
  refine ⟨I ∪ K,J ∪ L,?_,?_,by rwa [union_comm],by rwa [union_comm]⟩
  · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hij,disjoint_of_subset_left hIT (disjoint_of_subset_right hLS disjoint_sdiff_right)⟩,
      ⟨disjoint_of_subset_left hKS (disjoint_of_subset_right hJT disjoint_sdiff_left),hkl⟩⟩
  · rw [show (I ∪ K) ∪ (J ∪ L) = (I ∪ J) ∪ (K ∪ L) by tauto_set,hut,hus]
    tauto_set

/-- A partition after contraction of an independent singleton lifts. -/
theorem attach_singleton {M N : Matroid E} {S : Set E} {e : E}
    (he : e ∈ S) (hI : M.Indep {e})
    (h : Partitioned (M ／ {e}) N (S \ {e})) : Partitioned M N S := by
  obtain ⟨I,J,hd,hU,hi,hj⟩ := h
  have hJS : J ⊆ S \ {e} := hU ▸ subset_union_right
  have hne : e ∉ J := fun h => (hJS h).2 (by simp)
  have hI' := (hI.isBasis_self.contract_indep_iff.mp hi).1
  refine ⟨I ∪ {e},J,?_,?_,hI',hj⟩
  · rw [disjoint_union_left]; exact ⟨hd,disjoint_singleton_left.mpr hne⟩
  · rw [show (I ∪ {e}) ∪ J = (I ∪ J) ∪ {e} by tauto_set,hU]
    exact diff_union_of_subset (singleton_subset_iff.mpr he)

/-- Finite two-matroid partition theorem (the rank-inequality direction).
No matroid union or intersection theorem is imported. -/
theorem partition_of_feasible {M N : Matroid E} {S : Set E}
    (hf : S.Finite) (h : Feasible M N S) : Partitioned M N S := by
  classical
  have main : ∀ n : ℕ, ∀ S : Set E, S.Finite → S.ncard = n →
      ∀ M N : Matroid E, Feasible M N S → Partitioned M N S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hS hcard M N h
      by_cases hemp : S = ∅
      · subst S; exact ⟨∅,∅,by simp,by simp,M.empty_indep,N.empty_indep⟩
      by_cases ht : ∃ T : Set E, T ⊂ S ∧ T.Nonempty ∧ T.ncard = rank M T + rank N T
      · obtain ⟨T,hTS,hne,htight⟩ := ht
        have hTf := hS.subset hTS.subset
        have hTlt : T.ncard < n := hcard ▸ ncard_lt_ncard hTS hS
        have hSdiff : (S \ T).ncard < n := by
          have hpos := (ncard_pos hTf).2 hne
          have hsum := ncard_diff_add_ncard_of_subset hTS.subset hS
          omega
        have p₁ := ih T.ncard hTlt T hTf rfl M N (fun U hU => h U (hU.trans hTS.subset))
        have p₂ := ih (S \ T).ncard hSdiff (S \ T) hS.diff rfl (M ／ T) (N ／ T)
          (tight_contract_feasible hS hTS.subset h htight)
        exact join_tight_partitions hS hTS.subset htight p₁ p₂
      · have strict : ∀ U ⊂ S, U.Nonempty → U.ncard < rank M U + rank N U := by
          intro U hU hne
          have hle := h U hU.subset
          exact lt_of_le_of_ne hle (fun heq => ht ⟨U,hU,hne,heq⟩)
        obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hemp
        have hlt : (S \ {e}).ncard < n := hcard ▸ ncard_diff_singleton_lt_of_mem he hS
        have hsingle := h {e} (singleton_subset_iff.mpr he)
        rw [ncard_singleton] at hsingle
        have hm := rank_le_card M (finite_singleton e)
        have hn := rank_le_card N (finite_singleton e)
        rw [ncard_singleton] at hm hn
        by_cases hM : rank M {e} = 1
        · have hi : M.Indep {e} := indep_of_rank_eq_card (finite_singleton e) (by rwa [ncard_singleton])
          exact attach_singleton he hi (ih _ hlt _ hS.diff rfl _ _
            (singleton_contract_feasible hS he hi strict))
        · have hN : rank N {e} = 1 := by omega
          have hi : N.Indep {e} := indep_of_rank_eq_card (finite_singleton e) (by rwa [ncard_singleton])
          exact partitioned_swap (attach_singleton he hi (ih _ hlt _ hS.diff rfl _ _
            (singleton_contract_feasible hS he hi (by simpa [add_comm] using strict))))
  exact main _ S hf rfl M N h

end BasisExchange.P1.Partition
