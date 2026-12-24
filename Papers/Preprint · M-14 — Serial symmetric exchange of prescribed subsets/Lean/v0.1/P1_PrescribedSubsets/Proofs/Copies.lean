import P1_PrescribedSubsets.Proofs.WalkSum
/-! Section 2.2. The direct sum of m copies has exact distance 5m. -/
namespace BasisExchange.P1.Obstruction
open Set Matroid Serial
noncomputable section
set_option maxHeartbeats 1500000

structure Instance where
  E : Type
  M : Matroid E
  A : Set E
  B : Set E
  X : Set E

def copies : ℕ → Instance
  | 0 => ⟨ExtraLabel 0,extraMatroid 0,leftLabels 0,rightLabels 0,∅⟩
  | m+1 =>
    let t := copies m
    ⟨t.E ⊕ Label,t.M.sum M₀,joinSets t.A (leftLabels 8),joinSets t.B (rightLabels 8),joinSets t.X X₀⟩

theorem repeated_distance (m : ℕ) :
    let t := copies m
    Finite t.E ∧ t.M.IsBase t.A ∧ t.M.IsBase t.B ∧ Disjoint t.A t.B ∧
      t.X ⊆ t.A \ t.B ∧ t.X.ncard = 4*m ∧ Distance t.M t.A t.B t.X (5*m) := by
  induction m with
  | zero =>
    simp only [copies,Nat.mul_zero]
    refine ⟨inferInstance,extra_left_base 0,extra_right_base 0,labels_disjoint 0,empty_subset _,ncard_empty _,?_,?_⟩
    · exact ⟨∅,empty_subset _,by simpa using Walk.start (extra_left_base 0) (extra_right_base 0)⟩
    · exact fun _ _ _ _ => Nat.zero_le _
  | succ m ih =>
    obtain ⟨hf,ha,hb,hd,hx,hc,hw⟩ := ih
    letI : Finite (copies m).E := hf
    simp only [copies,Nat.mul_succ]
    refine ⟨inferInstance,?_,?_,?_,?_,?_,add_distance hw (show Distance M₀ _ _ _ 5 from distance_five)⟩
    · simpa only [sum_isBase_iff,join_left,join_right] using And.intro ha M₀_left
    · simpa only [sum_isBase_iff,join_left,join_right] using And.intro hb M₀_right
    · rw [disjoint_left]
      rintro (a|b) <;> simp [joinSets]
      · exact fun h => disjoint_left.mp hd h
      · exact fun h => disjoint_left.mp (labels_disjoint 8) h
    · rintro (a|b) <;> simp [joinSets]
      · exact fun h => hx h
      · exact fun h => X₀_subset h
    · rw [join_card (toFinite _) (toFinite _),hc,X₀_card]
end
end BasisExchange.P1.Obstruction
