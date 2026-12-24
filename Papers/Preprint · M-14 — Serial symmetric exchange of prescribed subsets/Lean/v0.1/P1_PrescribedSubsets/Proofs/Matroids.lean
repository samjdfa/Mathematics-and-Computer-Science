import P1_PrescribedSubsets.Proofs.Triples
import Mathlib.Data.Matroid.Minor.Contract

namespace BasisExchange.P1.Triples
set_option maxHeartbeats 4000000
open Set
open Matroid
variable {E : Type}

def Tri (M : Matroid E) (i a b : E) : Prop :=
  i ≠ a ∧ i ≠ b ∧ a ≠ b ∧ M.IsBase {i,a,b}

theorem tri_swap (M : Matroid E) (i a b : E) : Tri M i a b ↔ Tri M a i b := by
  unfold Tri
  rw [Set.insert_comm i a]
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨h₁.symm,h₃,h₂,h₄⟩

theorem tri_cycle (M : Matroid E) (i a b : E) : Tri M i a b ↔ Tri M a b i := by
  have eq : ({i,a,b} : Set E) = {a,b,i} := by ext t; simp; tauto
  unfold Tri; rw [eq]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩; exact ⟨h₃,h₁.symm,h₂.symm,h₄⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩; exact ⟨h₂.symm,h₃.symm,h₁,h₄⟩

theorem tri_ground₁ {M : Matroid E} {i a b : E} (h : Tri M i a b) : i ∈ M.E :=
  h.2.2.2.subset_ground (by simp)
theorem tri_ground₂ {M : Matroid E} {i a b : E} (h : Tri M i a b) : a ∈ M.E :=
  h.2.2.2.subset_ground (by simp)
theorem tri_ground₃ {M : Matroid E} {i a b : E} (h : Tri M i a b) : b ∈ M.E :=
  h.2.2.2.subset_ground (by simp)

theorem tri_not_mem_closure {M : Matroid E} {i a b : E} (h : Tri M i a b) :
    b ∉ M.closure {i,a} := by
  have eq : ({i,a,b} : Set E) \ {b} = {i,a} := by
    ext x; simp only [mem_diff,mem_insert_iff,mem_singleton_iff]
    constructor <;> intro hx
    · tauto
    · rcases hx with rfl | rfl
      · exact ⟨Or.inl rfl,h.2.1⟩
      · exact ⟨Or.inr (Or.inl rfl),h.2.2.1⟩
  simpa only [eq] using h.2.2.2.indep.not_mem_closure_diff_of_mem (by simp : b ∈ ({i,a,b} : Set E))

theorem tri_iff_not_mem_closure {M : Matroid E} {i a b c : E}
    (h : Tri M i a b) (hc : c ∈ M.E) :
    Tri M i a c ↔ c ∉ M.closure {i,a} := by
  refine ⟨tri_not_mem_closure,?_⟩
  intro hn
  have eq : ({i,a,b} : Set E) \ {b} = {i,a} := by
    ext x; simp only [mem_diff,mem_insert_iff,mem_singleton_iff]
    constructor <;> intro hx
    · tauto
    · rcases hx with rfl | rfl
      · exact ⟨Or.inl rfl,h.2.1⟩
      · exact ⟨Or.inr (Or.inl rfl),h.2.2.1⟩
  have H := h.2.2.2.exchange_base_of_not_mem_closure (e := b) (f := c) (by simp) (by rwa [eq]) hc
  rw [eq] at H
  have H' : ({i,a,c} : Set E) = insert c {i,a} := by ext x; simp; tauto
  refine ⟨h.1,?_,?_,H' ▸ ?_⟩
  · rintro rfl; exact hn (M.mem_closure_of_mem' (by simp) hc)
  · rintro rfl; exact hn (M.mem_closure_of_mem' (by simp) hc)
  · exact H

theorem tri_fork {M : Matroid E} {i a b c d : E}
    (h : Tri M i a b) (k : Tri M i c d) : Tri M i a c ∨ Tri M i a d := by
  by_contra hn
  push_neg at hn
  have hc : c ∈ M.closure {i,a} := by
    by_contra h'; exact hn.1 ((tri_iff_not_mem_closure h (tri_ground₂ k)).2 h')
  have hd : d ∈ M.closure {i,a} := by
    by_contra h'; exact hn.2 ((tri_iff_not_mem_closure h (tri_ground₃ k)).2 h')
  have hi : i ∈ M.closure {i,a} := M.mem_closure_of_mem' (by simp) (tri_ground₁ h)
  have hsub : ({i,c,d} : Set E) ⊆ M.closure {i,a} := by
    intro x hx; simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcl := M.closure_subset_closure_of_subset_closure hsub
  rw [k.2.2.2.closure_eq] at hcl
  exact tri_not_mem_closure h (hcl (tri_ground₃ h))

def matroidGeometry (N : Bool → Matroid E) : Geometry E where
  T s := Tri (N s)
  swap s := tri_swap (N s)
  cycle s := tri_cycle (N s)
  distinct _ _ _ _ h := ⟨h.1,h.2.1,h.2.2.1⟩
  fork _ _ _ _ _ _ h k := tri_fork h k

/-- Symmetric exchange between two bases, using circuit-cocircuit orthogonality. -/
theorem symmetric_exchange {M : Matroid E} {U V : Set E} {a : E}
    (hU : M.IsBase U) (hV : M.IsBase V) (ha : a ∈ U \ V) :
    ∃ b ∈ V \ U, M.IsBase (insert b (U \ {a})) ∧ M.IsBase (insert a (V \ {b})) := by
  let C := M.fundCircuit a V
  let K := M.fundCocircuit a U
  have hC : M.IsCircuit C := hV.fundCircuit_isCircuit (hU.subset_ground ha.1) ha.2
  have hK : M.IsCocircuit K := M.fundCocircuit_isCocircuit ha.1 hU
  have hait : a ∈ C ∩ K := ⟨M.mem_fundCircuit a V,M.mem_fundCocircuit a U⟩
  have hnt := hC.isCocircuit_inter_nontrivial hK ⟨a,hait⟩
  obtain ⟨b,hb,hne⟩ := hnt.exists_ne a
  have hbV : b ∈ V := ((M.fundCircuit_subset_insert a V) hb.1).resolve_left hne
  have hbU : b ∉ U := ((M.fundCocircuit_subset_insert_compl a U) hb.2).resolve_left hne |>.2
  have hbu := (hU.mem_fundCocircuit_iff_mem_fundCircuit).1 hb.2
  have hI := (hU.indep.mem_fundCircuit_iff (by rw [hU.closure_eq]; exact hV.subset_ground hbV) hbU).1 hbu
  have hJ := (hV.indep.mem_fundCircuit_iff (by rw [hV.closure_eq]; exact hU.subset_ground ha.1) ha.2).1 hb.1
  refine ⟨b,⟨hbV,hbU⟩,?_,?_⟩
  · simpa [insert_diff_singleton_comm hne] using hU.exchange_isBase_of_indep' ha.1 hbU hI
  · simpa [insert_diff_singleton_comm hne.symm] using hV.exchange_isBase_of_indep' hbV ha.2 hJ

/-- The two matroid reduction with arbitrary fixed independent part C and
changing set T. The hypotheses explicitly enforce the reduced ground. -/
theorem common_bases_iff {M : Matroid E} {C R T : Set E}
    (hC : M.Indep C) (_hR : R ⊆ M.E) (hcR : Disjoint C R)
    (hspan : M.Spanning R) (hT : T ⊆ R) :
    (M ／ C).IsBase T ∧ ((M ↾ R)✶).IsBase T ↔
      M.IsBase (C ∪ T) ∧ M.IsBase (R \ T) := by
  rw [hC.contract_isBase_iff, Matroid.dual_isBase_iff']
  rw [Matroid.restrict_ground_eq, hspan.isBase_restrict_iff]
  have hd : Disjoint T C := disjoint_of_subset_left hT hcR.symm
  simp [union_comm T C,hd,hT,diff_subset]


/-- The cocircuit complement of a rank-two span from a basis triple. -/
theorem tri_compl_isCocircuit {M : Matroid E} {i a b : E} (h : Tri M i a b) :
    M.IsCocircuit (M.E \ M.closure {i,a}) := by
  have eq : ({i,a,b} : Set E) \ {b} = {i,a} := by
    ext x; simp only [mem_diff,mem_insert_iff,mem_singleton_iff]
    constructor <;> intro hx
    · tauto
    · rcases hx with rfl | rfl
      · exact ⟨Or.inl rfl,h.2.1⟩
      · exact ⟨Or.inr (Or.inl rfl),h.2.2.1⟩
  simpa only [eq] using h.2.2.2.compl_closure_diff_singleton_isCocircuit (by simp : b ∈ ({i,a,b} : Set E))

/-- §3, hyperplane-cover impossibility in the two reduced matroids.
Here the hyperplanes are displayed as closures of two elements in basis triples. -/
theorem no_singleton_cover {M : Matroid E} {C R : Set E}
    (hR : R ⊆ M.E) (hground : M.E \ C = R)
    {i a b j c d x : E}
    (h₁ : Tri (M ／ C) i a b) (h₂ : Tri ((M ↾ R)✶) j c d)
    (hx : x ∈ R) :
    ¬ ((M ／ C).closure {i,a} ∪ ((M ↾ R)✶).closure {j,c} = R \ {x}) := by
  intro h
  have hK := (tri_compl_isCocircuit h₁).of_contract
  have hD := (tri_compl_isCocircuit h₂).isCircuit
  rw [Matroid.dual_dual, Matroid.dual_ground, Matroid.restrict_ground_eq] at hD
  have hD' := (Matroid.restrict_isCircuit_iff hR).1 hD
  rw [Matroid.contract_ground, hground] at hK
  apply hD'.1.inter_isCocircuit_ne_singleton hK (e := x)
  ext z
  have he : z ∈ (M ／ C).closure {i,a} ∪ ((M ↾ R)✶).closure {j,c} ↔ z ∈ R \ {x} := by rw [h]
  simp only [mem_union,mem_diff,mem_singleton_iff,mem_inter_iff] at he ⊢
  constructor
  · intro hn
    by_contra hne
    have := he.mpr ⟨hn.1.1,hne⟩
    exact this.elim hn.2.2 hn.1.2
  · rintro rfl
    have hn : ¬ (z ∈ (M ／ C).closure {i,a} ∨ z ∈ ((M ↾ R)✶).closure {j,c}) := by
      intro h; exact (he.mp h).2 rfl
    tauto


def reduced (M : Matroid E) (C R : Set E) : Bool → Matroid E
  | false => M ／ C
  | true => (M ↾ R)✶

theorem reduced_common_iff {M : Matroid E} {C R : Set E} {a b c : E}
    (hC : M.Indep C) (hR : R ⊆ M.E) (hcR : Disjoint C R)
    (hspan : M.Spanning R) (hT : ({a,b,c} : Set E) ⊆ R)
    (hne : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    (matroidGeometry (reduced M C R)).G a b c ↔
      M.IsBase (C ∪ {a,b,c}) ∧ M.IsBase (R \ {a,b,c}) := by
  change Tri (M ／ C) a b c ∧ Tri ((M ↾ R)✶) a b c ↔ _
  unfold Tri
  rw [← common_bases_iff hC hR hcR hspan hT]
  tauto

/-- §3, ordinary symmetric exchange expressed in the common-basis system. -/
theorem reduced_exchange {M : Matroid E} {C X B : Set E}
    (hC : M.Indep C) (hR : X ∪ B ⊆ M.E) (hcR : Disjoint C (X ∪ B))
    (hspan : M.Spanning (X ∪ B)) :
    (matroidGeometry (reduced M C (X ∪ B))).Exchange X B := by
  let D := matroidGeometry (reduced M C (X ∪ B))
  intro a b c h ha hb hc
  have hne := D.distinct false a b c h.1
  have hT : ({a,b,c} : Set E) ⊆ X ∪ B := by
    intro x hx; simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  obtain ⟨hl,hr⟩ := (reduced_common_iff hC hR hcR hspan hT hne).1 h
  have ha' : a ∈ (C ∪ {a,b,c}) \ ((X ∪ B) \ {a,b,c}) := by simp
  obtain ⟨d,hd,hld,hrd⟩ := symmetric_exchange hl hr ha'
  have hdR := hd.1.1
  have nd : d ≠ a := fun e => hd.1.2 (by simp [e])
  have ndb : d ≠ b := fun e => hd.1.2 (by simp [e])
  have ndc : d ≠ c := fun e => hd.1.2 (by simp [e])
  have hT' : ({d,b,c} : Set E) ⊆ X ∪ B := by
    intro t ht; simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  refine ⟨d,hdR,nd,(reduced_common_iff hC hR hcR hspan hT' ⟨ndb,ndc,hne.2.2⟩).2 ⟨?_,?_⟩⟩
  · have eq : insert d ((C ∪ {a,b,c}) \ {a}) = C ∪ {d,b,c} := by
      have haC : a ∉ C := fun h => (disjoint_left.1 hcR) h ha
      ext t; by_cases e : t = a
      · subst t; simp [haC,nd.symm,hne.1,hne.2.1]
      · simp [e]
    rwa [eq] at hld
  · have eq : insert a (((X ∪ B) \ {a,b,c}) \ {d}) = (X ∪ B) \ {d,b,c} := by
      ext t
      by_cases e : t = a
      · subst t; simp [ha,nd.symm,hne.1,hne.2.1]
      · simp [e]; tauto
    rwa [eq] at hrd

/-- The rank-three conclusion on disjoint bases, with the replacement
lemma explicitly retained as a hypothesis. -/
theorem reduced_serial_of_replacement {M : Matroid E} {C X B : Set E}
    (hC : M.Indep C) (hR : X ∪ B ⊆ M.E) (hcR : Disjoint C (X ∪ B))
    (hspan : M.Spanning (X ∪ B)) (hA : M.IsBase (C ∪ X)) (hB : M.IsBase B)
    (hXB : Disjoint X B) {a b c : E} (ho : Geometry.Order X a b c)
    (rep : (matroidGeometry (reduced M C (X ∪ B))).Replacement X B) :
    (matroidGeometry (reduced M C (X ∪ B))).Serial X B := by
  have hT : ({a,b,c} : Set E) ⊆ X ∪ B := by rw [← ho.1]; exact subset_union_left
  apply Geometry.serial_of_replacement _ (reduced_exchange hC hR hcR hspan) rep ho
  apply (reduced_common_iff hC hR hcR hspan hT ho.2).2
  rw [← ho.1]
  refine ⟨hA,?_⟩
  have eq : (X ∪ B) \ X = B := by
    ext x; constructor
    · exact fun h => h.1.resolve_left h.2
    · exact fun h => ⟨Or.inr h,fun hh => disjoint_left.1 hXB hh h⟩
  rwa [eq]

end BasisExchange.P1.Triples
