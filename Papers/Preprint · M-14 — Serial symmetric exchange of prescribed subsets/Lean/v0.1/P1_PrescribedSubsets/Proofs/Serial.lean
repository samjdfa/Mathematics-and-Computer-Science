import P1_PrescribedSubsets.Proofs.Core

/-! The unconditional positive prescribed-triple theorem, expressed on the
original pair of matroid bases and not on a contracted auxiliary system. -/
namespace BasisExchange.P1.Triples
open Set Matroid
variable {E : Type}
set_option maxHeartbeats 1000000

/-- Definition 1.1 at k=3. The original prescribed labels occur once,
the received labels are distinct and originally on the other side,
and both displayed holdings are bases at each prefix. -/
def SerialTriple (M : Matroid E) (A B X : Set E) : Prop :=
  ∃ x y z i d e : E, Geometry.Order X x y z ∧
    i ∈ B \ A ∧ d ∈ B \ A ∧ e ∈ B \ A ∧ i ≠ d ∧ i ≠ e ∧ d ≠ e ∧
    M.IsBase ((A \ {x}) ∪ {i}) ∧ M.IsBase ((B \ {i}) ∪ {x}) ∧
    M.IsBase ((A \ {x,y}) ∪ {i,d}) ∧ M.IsBase ((B \ {i,d}) ∪ {x,y}) ∧
    M.IsBase ((A \ {x,y,z}) ∪ {i,d,e}) ∧ M.IsBase ((B \ {i,d,e}) ∪ {x,y,z})

/-- The basis-state notation in the reduced proof is exactly the
prefix notation of Definition 1.1. -/
theorem prefix_state_equalities {A B X P Q : Set E}
    (hXA : X ⊆ A) (hPX : P ⊆ X) (hQB : Q ⊆ B) (hd : Disjoint X B) :
    (A \ X) ∪ ((X \ P) ∪ Q) = (A \ P) ∪ Q ∧
      (X ∪ B) \ ((X \ P) ∪ Q) = (B \ Q) ∪ P := by
  constructor <;> tauto_set

private theorem first_remaining {X : Set E} {x y z : E}
    (ho : Geometry.Order X x y z) : X \ {x} = {y,z} := by
  rcases ho with ⟨rfl,hxy,hxz,hyz⟩
  ext t; simp only [mem_diff,mem_insert_iff,mem_singleton_iff]
  constructor
  · tauto
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl),hxy.symm⟩
    · exact ⟨Or.inr (Or.inr rfl),hxz.symm⟩

private theorem second_remaining {X : Set E} {x y z : E}
    (ho : Geometry.Order X x y z) : X \ {x,y} = {z} := by
  rcases ho with ⟨rfl,hxy,hxz,hyz⟩
  ext t; simp only [mem_diff,mem_insert_iff,mem_singleton_iff]
  constructor
  · tauto
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl),fun h => h.elim hxz.symm hyz.symm⟩

private theorem ground_diff {A B X : Set E} (hd : Disjoint A B) (hX : X ⊆ A) :
    (A ∪ B) \ (A \ X) = X ∪ B := by tauto_set

/-- The new triple proof has no endpoint hypothesis, for two disjoint
finite bases whose union is the matroid ground. -/
theorem prescribed_triple_disjoint_ground {M : Matroid E} {A B X : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) (hf : A.Finite) (hd : Disjoint A B)
    (hground : M.E = A ∪ B) (hX : X ⊆ A) (h3 : X.ncard = 3) :
    SerialTriple M A B X := by
  let C := A \ X
  have hC : M.Indep C := hA.indep.subset diff_subset
  have hCA : C ∪ X = A := diff_union_of_subset hX
  have hXB : Disjoint X B := hd.mono_left hX
  have hR : X ∪ B ⊆ M.E := union_subset (hX.trans hA.subset_ground) hB.subset_ground
  have hcR : Disjoint C (X ∪ B) := by
    rw [disjoint_union_right]
    exact ⟨disjoint_sdiff_left,hd.mono_left diff_subset⟩
  have hground' : M.E \ C = X ∪ B := by rw [hground]; exact ground_diff hd hX
  have hspan := hB.spanning_of_superset (subset_union_right : B ⊆ X ∪ B) hR
  have hA' : M.IsBase (C ∪ X) := hCA.symm ▸ hA
  obtain ⟨Y,hYB,hYn,hY₁,hY₂⟩ := multiple_exchange_disjoint hA hB hf hd hX
  have hY3 : Y.ncard = 3 := hYn.trans h3
  obtain ⟨u,v,w,huv,huw,hvw,hYeq⟩ := ncard_eq_three.mp hY3
  have hu : u ∈ B := hYB (by rw [hYeq]; simp)
  have hv : v ∈ B := hYB (by rw [hYeq]; simp)
  have hw : w ∈ B := hYB (by rw [hYeq]; simp)
  have hy₁ : M.IsBase (C ∪ {u,v,w}) := by rw [← hYeq]; exact hY₁
  have hy₂ : M.IsBase ((X ∪ B) \ {u,v,w}) := by
    have eqY := (prefix_state_equalities hX (Subset.rfl : X ⊆ X) hYB hXB).2
    rw [diff_self,empty_union] at eqY
    rw [← hYeq,eqY]; exact hY₂
  obtain ⟨a,b,c,hab,hac,hbc,hXeq⟩ := ncard_eq_three.mp h3
  obtain ⟨x,y,z,i,d,e,ho,hi,hd',he,hid,hie,hde,h₁a,h₁b,h₂a,h₂b,h₃a,h₃b⟩ :=
    prescribed_triple_of_endpoint hC hR hcR hground' hspan hA' hB hXB
      ⟨hXeq,hab,hac,hbc⟩ hu hv hw ⟨huv,huw,hvw⟩ hy₁ hy₂
  have him : i ∉ A := fun h => disjoint_left.1 hd h hi
  have hdm : d ∉ A := fun h => disjoint_left.1 hd h hd'
  have hem : e ∉ A := fun h => disjoint_left.1 hd h he
  have p1 : ({x} : Set E) ⊆ X := singleton_subset_iff.mpr ho.mem₁
  have p2 : ({x,y} : Set E) ⊆ X := insert_subset ho.mem₁ (singleton_subset_iff.mpr ho.mem₂)
  have p3 : ({x,y,z} : Set E) ⊆ X := by rw [← ho.1]
  have q1 : ({i} : Set E) ⊆ B := singleton_subset_iff.mpr hi
  have q2 : ({i,d} : Set E) ⊆ B := insert_subset hi (singleton_subset_iff.mpr hd')
  have q3 : ({i,d,e} : Set E) ⊆ B := insert_subset hi (insert_subset hd' (singleton_subset_iff.mpr he))
  have eq1 : (X \ {x}) ∪ {i} = {i,y,z} := by rw [first_remaining ho]; ext l; simp [or_assoc,or_left_comm,or_comm]
  have eq2 : (X \ {x,y}) ∪ {i,d} = {i,d,z} := by rw [second_remaining ho]; ext l; simp [or_assoc,or_left_comm,or_comm]
  have eq3 : (X \ {x,y,z}) ∪ {i,d,e} = {i,d,e} := by rw [← ho.1,diff_self,empty_union]
  have hs1 := prefix_state_equalities hX p1 q1 hXB
  have hs2 := prefix_state_equalities hX p2 q2 hXB
  have hs3 := prefix_state_equalities hX p3 q3 hXB
  rw [eq1] at hs1
  rw [eq2] at hs2
  rw [eq3] at hs3
  refine ⟨x,y,z,i,d,e,ho,⟨hi,him⟩,⟨hd',hdm⟩,⟨he,hem⟩,hid,hie,hde,?_,?_,?_,?_,?_,?_⟩
  · rw [← hs1.1]; exact h₁a
  · rw [← hs1.2]; exact h₁b
  · rw [← hs2.1]; exact h₂a
  · rw [← hs2.2]; exact h₂b
  · rw [← hs3.1]; exact h₃a
  · rw [← hs3.2]; exact h₃b

/-- The positive prescribed-triple result of Theorem 1.2.
Only the original basis, finiteness, and prescribed three-set hypotheses
remain. The conclusion is Definition 1.1. -/
theorem prescribed_triple {M : Matroid E} {A B X : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) (hf : A.Finite)
    (hX : X ⊆ A \ B) (h3 : X.ncard = 3) : SerialTriple M A B X := by
  obtain ⟨ha,hb⟩ := core_bases hA hB
  obtain ⟨x,y,z,i,d,e,ho,hi,hd,he,hid,hie,hde,h₁a,h₁b,h₂a,h₂b,h₃a,h₃b⟩ :=
    prescribed_triple_disjoint_ground ha hb hf.diff
      (by tauto_set : Disjoint (A \ B) (B \ A)) (core_ground M A B) hX h3
  have h₁X : ({x} : Set E) ⊆ A \ B := singleton_subset_iff.mpr (hX ho.mem₁)
  have h₂X : ({x,y} : Set E) ⊆ A \ B :=
    insert_subset (hX ho.mem₁) (singleton_subset_iff.mpr (hX ho.mem₂))
  have h₃X : ({x,y,z} : Set E) ⊆ A \ B := ho.1 ▸ hX
  have hi' := hi.1
  have hd' := hd.1
  have he' := he.1
  have h₁Y : ({i} : Set E) ⊆ B \ A := singleton_subset_iff.mpr hi'
  have h₂Y : ({i,d} : Set E) ⊆ B \ A := insert_subset hi' (singleton_subset_iff.mpr hd')
  have h₃Y : ({i,d,e} : Set E) ⊆ B \ A :=
    insert_subset hi' (insert_subset hd' (singleton_subset_iff.mpr he'))
  exact ⟨x,y,z,i,d,e,ho,hi',hd',he',hid,hie,hde,
    lift_left hA hB h₁X h₁a,lift_right hA hB h₁Y h₁b,
    lift_left hA hB h₂X h₂a,lift_right hA hB h₂Y h₂b,
    lift_left hA hB h₃X h₃a,lift_right hA hB h₃Y h₃b⟩

/-- Standard finite-ground formulation. -/
theorem prescribed_triple_finite {M : Matroid E} {A B X : Set E}
    (hfin : M.E.Finite) (hA : M.IsBase A) (hB : M.IsBase B)
    (hX : X ⊆ A \ B) (h3 : X.ncard = 3) : SerialTriple M A B X :=
  prescribed_triple hA hB (hfin.subset hA.subset_ground) hX h3

end BasisExchange.P1.Triples
