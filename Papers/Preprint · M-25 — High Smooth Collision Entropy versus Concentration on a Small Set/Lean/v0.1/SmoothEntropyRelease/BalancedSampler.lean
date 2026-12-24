import SmoothEntropyRelease.ExactOverlap

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def rankResidue {s k : ℕ} (hk : 0 < k) (i : Fin s) : Fin k :=
  ⟨i.val % k, Nat.mod_lt _ hk⟩

/-- A residue fiber consists of whole quotient blocks and one extra
point exactly when the residue is below the final remainder. -/
theorem residue_fiber_card {s k : ℕ} (hk : 0 < k) (a : Fin k) :
    Fintype.card {i : Fin s // rankResidue hk i = a} =
      s/k + if a.val < s%k then 1 else 0 := by
  let n := s/k + if a.val < s%k then 1 else 0
  have hs : (s/k)*k + s%k = s := by
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div s k
  have ht := Nat.mod_lt s hk
  have hf (j : ℕ) : j*k + a.val < s ↔ j < n := by
    have ha := a.isLt
    by_cases hr : a.val < s%k
    · simp only [n, if_pos hr]
      constructor
      · intro hj
        by_contra! h
        have hm := Nat.mul_le_mul_right k h
        rw [Nat.add_mul, one_mul] at hm
        omega
      · intro hj
        have hm := Nat.mul_le_mul_right k (show j ≤ s/k by omega)
        omega
    · simp only [n, if_neg hr,add_zero]
      constructor
      · intro hj
        by_contra! h
        have hm := Nat.mul_le_mul_right k h
        omega
      · intro hj
        have hm := Nat.mul_le_mul_right k (show j+1 ≤ s/k by omega)
        rw [Nat.add_mul,one_mul] at hm
        omega
  let e : {i : Fin s // rankResidue hk i = a} ≃ Fin n :=
    { toFun := fun i => ⟨i.val.val/k, (hf _).mp (by
        have h := congrArg Fin.val i.property
        change i.val.val % k = a.val at h
        rw [← h]
        simpa [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div] using i.val.isLt)⟩
      invFun := fun j => ⟨⟨j.val*k + a.val,(hf _).mpr j.isLt⟩,by
        apply Fin.ext
        change (j.val*k + a.val) % k = a.val
        simp [Nat.add_mod,Nat.mod_eq_of_lt a.isLt]⟩
      left_inv := by
        intro i
        apply Subtype.ext
        apply Fin.ext
        have h := congrArg Fin.val i.property
        change i.val.val % k = a.val at h
        change (i.val.val / k)*k + a.val = i.val.val
        rw [← h]
        simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div i.val.val k
      right_inv := by
        intro j
        apply Fin.ext
        change (j.val*k+a.val)/k = j.val
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hk,
          Nat.div_eq_of_lt a.isLt, zero_add] }
  simpa [n] using Fintype.card_congr e

def balancedTwoGroupSampler {s t k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    Fin (s+t) → Fin (k+l) :=
  Fin.addCases (fun i => (rankResidue hk i).castAdd l) (fun j => (rankResidue hl j).natAdd k)

private theorem first_group_fiber {s t k l : ℕ} (hk : 0 < k) (hl : 0 < l) (a : Fin k) :
    {i : Fin (s+t) // balancedTwoGroupSampler hk hl i = a.castAdd l} ≃
      {i : Fin s // rankResidue hk i = a} where
  toFun i := ⟨⟨i.val.val,by
      have hi := i.property
      revert hi
      exact Fin.addCases (fun j _ => j.isLt) (fun j hj => by
        have he := congrArg Fin.val hj
        simp [balancedTwoGroupSampler] at he
        have ha := a.isLt
        omega) i.val⟩,by
    have hi := i.property
    revert hi
    apply Fin.addCases (n := s) (m := t) _ _ i.val
    · intro j h
      apply Fin.ext
      simpa [balancedTwoGroupSampler] using congrArg Fin.val h
    · intro j h
      have he := congrArg Fin.val h
      simp [balancedTwoGroupSampler] at he
      have ha := a.isLt
      omega⟩
  invFun i := ⟨i.val.castAdd t,by simp [balancedTwoGroupSampler,i.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem balanced_first_group_counts {s t k l : ℕ} (hk : 0 < k) (hl : 0 < l) (a : Fin k) :
    Fintype.card {i : Fin (s+t) // balancedTwoGroupSampler hk hl i = a.castAdd l} =
      s/k + if a.val < s%k then 1 else 0 := by
  rw [Fintype.card_congr (first_group_fiber hk hl a)]
  exact residue_fiber_card hk a

private theorem second_group_fiber {s t k l : ℕ} (hk : 0 < k) (hl : 0 < l) (a : Fin l) :
    {i : Fin (s+t) // balancedTwoGroupSampler hk hl i = a.natAdd k} ≃
      {i : Fin t // rankResidue hl i = a} where
  toFun i := ⟨⟨i.val.val-s,by have hi := i.val.isLt; omega⟩,by
    have hi := i.property
    revert hi
    apply Fin.addCases (n := s) (m := t) _ _ i.val
    · intro j h
      have he := congrArg Fin.val h
      simp [balancedTwoGroupSampler] at he
      have hr := (rankResidue hk j).isLt
      omega
    · intro j h
      have he := congrArg Fin.val h
      simp [balancedTwoGroupSampler] at he
      apply Fin.ext
      simpa using he⟩
  invFun i := ⟨i.val.natAdd s,by simp [balancedTwoGroupSampler,i.property]⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change s + (i.val.val-s) = i.val.val
    have hi := i.property
    revert hi
    apply Fin.addCases (n := s) (m := t) _ _ i.val
    · intro j h
      have he := congrArg Fin.val h
      simp [balancedTwoGroupSampler] at he
      have hr := (rankResidue hk j).isLt
      omega
    · intro j _
      simp
  right_inv i := by apply Subtype.ext; apply Fin.ext; simp

theorem balanced_second_group_counts {s t k l : ℕ} (hk : 0 < k) (hl : 0 < l) (a : Fin l) :
    Fintype.card {i : Fin (s+t) // balancedTwoGroupSampler hk hl i = a.natAdd k} =
      t/l + if a.val < t%l then 1 else 0 := by
  rw [Fintype.card_congr (second_group_fiber hk hl a)]
  exact residue_fiber_card hl a

/-- The two rank intervals realize precisely the two independently
balanced allocations on the designated label groups. -/
theorem balanced_candidate_realized {S D s k : ℕ}
    (hs : s ≤ S) (hk : k < D) (hk0 : 0 < k) :
    ∃ C : Fin S → Fin D,
      (∀ a : Fin k, Fintype.card {i : Fin S //
        (C i).val = a.val} = s/k + if a.val < s%k then 1 else 0) ∧
      (∀ a : Fin (D-k), Fintype.card {i : Fin S //
        (C i).val = k + a.val} = (S-s)/(D-k) + if a.val < (S-s)%(D-k) then 1 else 0) := by
  let es := finCongr (Nat.add_sub_of_le hs).symm
  let ed := finCongr (Nat.add_sub_of_le hk.le)
  let C := ed ∘ balancedTwoGroupSampler (s := s) (t := S-s) hk0 (Nat.sub_pos_of_lt hk) ∘ es
  refine ⟨C, ?_,?_⟩
  · intro a
    let F (i : Fin (s+(S-s))) :=
      balancedTwoGroupSampler hk0 (Nat.sub_pos_of_lt hk) i = a.castAdd (D-k)
    have he : {i : Fin S // (C i).val = a.val} ≃ {i : Fin (s+(S-s)) // F i} :=
      es.subtypeEquiv (by
        intro i
        change (C i).val = a.val ↔ F (es i)
        apply Iff.intro
        · exact fun h => Fin.ext h
        · exact fun h => congrArg Fin.val h)
    rw [Fintype.card_congr he]
    exact balanced_first_group_counts hk0 (Nat.sub_pos_of_lt hk) a
  · intro a
    let F (i : Fin (s+(S-s))) :=
      balancedTwoGroupSampler hk0 (Nat.sub_pos_of_lt hk) i = a.natAdd k
    have he : {i : Fin S // (C i).val = k + a.val} ≃ {i : Fin (s+(S-s)) // F i} :=
      es.subtypeEquiv (by
        intro i
        change (C i).val = k+a.val ↔ F (es i)
        apply Iff.intro
        · exact fun h => Fin.ext h
        · exact fun h => congrArg Fin.val h)
    rw [Fintype.card_congr he]
    exact balanced_second_group_counts hk0 (Nat.sub_pos_of_lt hk) a

end
end SmoothEntropyRelease
