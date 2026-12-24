import Mathlib.Data.Matroid.Dual

/-! P2, Lemma 3.2. Only the new basis on the B side needs to be tested. -/
namespace BasisExchange.P2
open Set
variable {E : Type} {M : Matroid E} {B X Y : Set E} {a b : E}

private theorem receive {U V : Set E} (hU : M.IsBase U) (hV : M.IsBase V)
    (ha : a ∈ V \ U) : ∃ y ∈ U \ V, M.IsBase (insert a (U \ {y})) := by
  obtain ⟨y,hy,h⟩ := hU.compl_isBase_dual.exchange hV.compl_isBase_dual
    (e := a) ⟨⟨hV.subset_ground ha.1,ha.2⟩,fun h => h.2 ha.1⟩
  have hY : y ∈ U := by
    by_contra no
    exact hy.2 ⟨hy.1.1,no⟩
  refine ⟨y,⟨hY,hy.1.2⟩,?_⟩
  have h' := (Matroid.dual_isBase_iff'.mp h).1
  have eq : M.E \ insert y ((M.E \ U) \ {a}) = insert a (U \ {y}) := by
    ext x
    by_cases hxa : x = a
    · subst x
      have ne : a ≠ y := by rintro rfl; exact ha.2 hY
      simp [ne,hV.subset_ground ha.1]
    by_cases hxy : x = y
    · simp [hxy,Ne.symm (show a ≠ y from hxy ▸ Ne.symm hxa)]
    by_cases hx : x ∈ U
    · simp [hxa,hxy,hx,hU.subset_ground hx]
    · simp [hxa,hxy,hx]
  rwa [eq] at h'

/-- Keep Y fixed while forcing b to be among the elements removed. -/
theorem vary_out (hX : X ⊆ B) (hY : Disjoint B Y) (hb : b ∈ B)
    (ha : a ∈ Y) (hT : M.IsBase ((B \ X) ∪ Y))
    (hN : M.IsBase (insert a (B \ {b}))) :
    ∃ x ∈ X, M.IsBase ((B \ insert b (X \ {x})) ∪ Y) := by
  by_cases hx : b ∈ X
  · exact ⟨b,hx,by simpa [insert_diff_singleton,insert_eq_of_mem hx] using hT⟩
  have hn : b ∉ Y := disjoint_left.mp hY hb
  have ne : b ≠ a := fun e => hn (e.symm ▸ ha)
  obtain ⟨x,hx',h⟩ := hT.exchange hN (e := b)
    ⟨Or.inl ⟨hb,hx⟩,by simp [ne]⟩
  have hxb : x ∈ B \ {b} :=
    (mem_insert_iff.mp hx'.1).resolve_left (by rintro rfl; exact hx'.2 (Or.inr ha))
  have hxX : x ∈ X := by
    by_contra n
    exact hx'.2 (Or.inl ⟨hxb.1,n⟩)
  refine ⟨x,hxX,?_⟩
  have hne : x ≠ b := hxb.2
  have eq : insert x (((B \ X) ∪ Y) \ {b}) = (B \ insert b (X \ {x})) ∪ Y := by
    ext z
    by_cases e : z = b
    · subst z; simp [hne.symm,hn]
    by_cases d : z = x
    · subst z; simp [hne,hX hxX]
    simp [e,d]
  rwa [eq] at h

/-- Keep X fixed while forcing a to be among the incoming elements. -/
theorem vary_in (hb : b ∈ X) (ha : a ∉ B)
    (hT : M.IsBase ((B \ X) ∪ Y)) (hN : M.IsBase (insert a (B \ {b}))) :
    ∃ y ∈ Y, M.IsBase ((B \ X) ∪ insert a (Y \ {y})) := by
  by_cases hy : a ∈ Y
  · exact ⟨a,hy,by simpa [insert_diff_singleton,insert_eq_of_mem hy] using hT⟩
  obtain ⟨y,h',h⟩ := receive hT hN (a := a) ⟨mem_insert _ _,by simp [ha,hy]⟩
  have sub : B \ X ⊆ insert a (B \ {b}) := by
    intro z hz
    exact Or.inr ⟨hz.1,by rintro (rfl : z = b); exact hz.2 hb⟩
  have hno : y ∉ B \ X := fun k => h'.2 (sub k)
  refine ⟨y,h'.1.resolve_left hno,?_⟩
  have eq : insert a (((B \ X) ∪ Y) \ {y}) = (B \ X) ∪ insert a (Y \ {y}) := by
    ext z
    by_cases e : z = y
    · subst z; simp only [mem_insert_iff,mem_diff,mem_singleton_iff,mem_union] at *
      tauto
    simp [e,or_left_comm,or_assoc]
  rwa [eq] at h
end BasisExchange.P2
