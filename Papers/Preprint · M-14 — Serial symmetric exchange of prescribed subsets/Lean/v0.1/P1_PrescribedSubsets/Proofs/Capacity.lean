import P1_PrescribedSubsets.Proofs.Cut
/-! Unrestricted-rank replacement and the two strict capacity inequalities.
The two sides play symmetric roles in the cocircuit formulation. -/
namespace BasisExchange.P1.Cut
open Set Matroid Triples Partition
variable {E : Type} {M N : Matroid E} {X B Y L R : Set E} {d b : E}
set_option maxHeartbeats 1500000

def Linked (M N : Matroid E) : Prop :=
  ∀ ⦃U V : Set E⦄, M.IsCocircuit U → N.IsCocircuit V →
    ∀ x ∈ U ∩ V, ∃ z ∈ U ∩ V, z ≠ x

theorem Linked.flip (h : Linked M N) : Linked N M := by
  intro U V hu hv x hx
  obtain ⟨z,hz,hne⟩ := h hv hu x ⟨hx.2,hx.1⟩
  exact ⟨z,⟨hz.2,hz.1⟩,hne⟩

theorem linked_reduction {C T : Set E} (hT : T ⊆ M.E) :
    Linked (M ／ C) ((M ↾ T)✶) := by
  intro U V hu hv x hx
  have hc := hv.isCircuit
  rw [dual_dual] at hc
  have h := (restrict_isCircuit_iff hT).mp hc
  obtain ⟨z,hz,hne⟩ := (h.1.isCocircuit_inter_nontrivial hu.of_contract
    ⟨x,hx.2,hx.1⟩).exists_ne x
  exact ⟨z,⟨hz.2,hz.1⟩,hne⟩

def Possible (M N : Matroid E) (X : Set E) (b : E) : Prop :=
  ∃ x ∈ X, M.IsBase (insert b (X \ {x})) ∧ N.IsBase (insert b (X \ {x}))

theorem replace_at (h : Split M N B d L R) (link : Linked M N)
    (hg : M.E ⊆ X ∪ B) (hd : Disjoint X B) (hx : M.IsBase X) (hx' : N.IsBase X)
    (hy : Y ⊆ B) (hm : M.IsBase Y) (hn : N.IsBase Y)
    (hb : b ∈ Y ∩ L) (hall : ∀ z ∈ L, z ∈ Y ∨ z ∈ M.closure {b}) :
    Possible M N X b := by
  have hbX : b ∉ X := fun he => disjoint_left.mp hd he (hy hb.1)
  obtain ⟨x,hxY,hs,hs'⟩ := symmetric_exchange hn hx' (show b ∈ Y \ X from ⟨hb.1,hbX⟩)
  have he : x ∉ N.closure (Y \ {b}) :=
    (((hn.indep.subset diff_subset).not_mem_closure_iff (hx'.subset_ground hxY.1)).mpr
      ⟨hs.indep,fun hh => hxY.2 hh.1⟩)
  have h₁ := hx.compl_closure_diff_singleton_isCocircuit hxY.1
  have h₂ := hn.compl_closure_diff_singleton_isCocircuit hb.1
  obtain ⟨z,⟨⟨hz,hzm⟩,_,hzn⟩,hne⟩ := link h₁ h₂ x
    ⟨⟨hx.subset_ground hxY.1,hx.indep.not_mem_closure_diff_of_mem hxY.1⟩,
      hx'.subset_ground hxY.1,he⟩
  refine ⟨x,hxY.1,hx.exchange_base_of_not_mem_closure hxY.1 ?_
    (hm.subset_ground hb.1),hs'⟩
  intro hbc
  have hzB : z ∈ B := (hg hz).resolve_left fun h => hzm
    (M.mem_closure_of_mem' (show z ∈ X \ {x} from ⟨h,hne⟩) hz)
  have hzL : z ∈ L := by
    by_contra hl
    have hr : z ∈ insert d R := by
      by_cases ze : z = d
      · exact Or.inl ze
      · exact Or.inr (((show z ∈ L ∪ R by rw [h.union_eq]; exact ⟨hzB,ze⟩)).resolve_left hl)
    have hsub : Y ∩ R ⊆ Y \ {b} := fun a ha =>
      ⟨ha.1,fun (eq : a = b) => disjoint_left.mp h.disj (eq.symm ▸ hb.2) ha.2⟩
    exact hzn (N.closure_subset_closure hsub ((h.quota Y hy hm hn).2.subset_closure hr))
  apply hzm
  rcases hall z hzL with hzY|hzcl
  · by_cases ze : z = b
    · exact ze.symm ▸ hbc
    · exact False.elim (hzn (N.mem_closure_of_mem' (show z ∈ Y \ {b} from ⟨hzY,ze⟩)
        (hn.subset_ground hzY)))
  · exact M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hbc) hzcl

theorem positive_quota (h : Split M N B d L R) (hy : Y ⊆ B)
    (hm : M.IsBase Y) (hn : N.IsBase Y) (hi : M.Indep {d}) :
    (Y ∩ L).Nonempty := by
  have he := (h.quota Y hy hm hn).1.subset_closure (mem_insert d L)
  by_contra hh
  rw [not_nonempty_iff_eq_empty.mp hh] at he
  have hf := hi.not_mem_closure_diff_of_mem (by simp : d ∈ ({d} : Set E))
  rw [diff_self] at hf
  exact hf he

/-- Lemma 3.3 when the first quota equals one. Swap the pair for the other side. -/
theorem rank_one_replacement (h : Split M N B d L R) (link : Linked M N)
    (hg : M.E ⊆ X ∪ B) (hd : Disjoint X B) (hx : M.IsBase X) (hx' : N.IsBase X)
    (hy : Y ⊆ B) (hm : M.IsBase Y) (hn : N.IsBase Y)
    (hi : M.Indep {d}) (hdB : d ∈ B) (h1 : (Y ∩ L).ncard = 1) :
    ∃ b ∈ Y ∩ L, Possible M N X b ∧ ∀ x ∈ X,
      (M.IsBase (insert b (X \ {x})) ↔ M.IsBase (insert d (X \ {x}))) := by
  obtain ⟨b,hb⟩ := ncard_eq_one.mp h1
  have hmem : b ∈ Y ∩ L := hb.symm ▸ mem_singleton b
  have hcl := (h.quota Y hy hm hn).1.subset_closure
  rw [hb] at hcl
  have hdb := hcl (mem_insert d L)
  have hzero := hi.not_mem_closure_diff_of_mem (by simp : d ∈ ({d} : Set E))
  rw [diff_self] at hzero
  have hbd : b ∈ M.closure {d} := by
    have he := M.closure_insert_congr (X := ∅) (e := d) (f := b) ⟨by simpa using hdb,hzero⟩
    simp only [insert_empty_eq] at he
    rw [he]; exact M.mem_closure_self _ (hm.subset_ground hmem.1)
  refine ⟨b,hmem,replace_at h link hg hd hx hx' hy hm hn hmem
    (fun z hz => Or.inr (hcl (mem_insert_of_mem _ hz))),?_⟩
  intro x hxx
  have norm (e : E) (he : e ∈ M.E) (heb : e ∉ X) :
      M.IsBase (insert e (X \ {x})) ↔ e ∉ M.closure (X \ {x}) :=
    ⟨fun hb' => ((hx.indep.subset diff_subset).not_mem_closure_iff he).mpr
      ⟨hb'.indep,fun he' => heb he'.1⟩,fun h => hx.exchange_base_of_not_mem_closure hxx h he⟩
  rw [norm b (hm.subset_ground hmem.1) (fun hh => disjoint_left.mp hd hh (hy hmem.1)),
    norm d (hi.subset_ground (mem_singleton d)) (fun hh => disjoint_left.mp hd hh hdB)]
  exact ⟨fun nb hdc => nb (M.closure_subset_closure_of_subset_closure
    (singleton_subset_iff.mpr hdc) hbd),fun nd hbc => nd
    (M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hbc) hdb)⟩

theorem spare (h : Split M N B d L R) (link : Linked M N)
    (hg : M.E ⊆ X ∪ B) (hd : Disjoint X B) (hx : M.IsBase X) (hx' : N.IsBase X)
    (hy : Y ⊆ B) (hm : M.IsBase Y) (hn : N.IsBase Y)
    (hi : M.Indep {d}) (hf : B.Finite) (no : ∀ b ∈ Y, ¬ Possible M N X b) :
    (Y ∩ L).ncard < L.ncard := by
  by_contra! hle
  have eq := eq_of_subset_of_ncard_le (inter_subset_right : Y ∩ L ⊆ L) hle
    (hf.subset (h.left.trans diff_subset))
  obtain ⟨b,hb⟩ := positive_quota h hy hm hn hi
  exact no b hb.1 (replace_at h link hg hd hx hx' hy hm hn hb
    (fun z hz => Or.inl ((show z ∈ Y ∩ L from eq.symm ▸ hz).1)))

end BasisExchange.P1.Cut
