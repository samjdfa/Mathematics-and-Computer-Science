import RB_RandomBases.Proofs.MatrixExposure

/-! The deterministic ordinary/spare choice rule and the completion
pivot since both residual rows lie in the same intersecting code. -/
namespace BasisExchange.RB

section Choices

variable {J : Type} [LinearOrder J]

def firstLabel (S : Finset J) : Option J :=
  if h : S.Nonempty then some (S.min' h) else none

theorem firstLabel_none (S : Finset J) : firstLabel S = none ↔ S = ∅ := by
  by_cases h : S.Nonempty
  · simp [firstLabel,h,Finset.nonempty_iff_ne_empty.mp h]
  · simp [firstLabel,h,Finset.not_nonempty_iff_eq_empty.mp h]

theorem firstLabel_mem {S : Finset J} {j : J} (h : firstLabel S = some j) : j ∈ S := by
  unfold firstLabel at h
  split_ifs at h with he
  · exact (Option.some.inj h) ▸ Finset.min'_mem S he
  · contradiction

theorem firstLabel_le {S : Finset J} {i j : J} (hi : firstLabel S = some i) (hj : j ∈ S) : i ≤ j := by
  unfold firstLabel at hi
  split_ifs at hi with h
  · exact (Option.some.inj hi) ▸ Finset.min'_le S j hj
  · contradiction

inductive OrdinaryTurn (J : Type) where
  | done
  | useOrdinary (j : J)
  | useSpare (j : J)
  | failed

def ordinaryTurn (ordinary spare : Finset J) (eligible : J → Bool) : OrdinaryTurn J :=
  if ordinary = ∅ then .done
  else match firstLabel (ordinary.filter fun j => eligible j = true) with
    | some j => .useOrdinary j
    | none => match firstLabel (spare.filter fun j => eligible j = true) with
      | some j => .useSpare j
      | none => .failed

theorem ordinaryTurn_ordinary {ordinary spare : Finset J} {eligible : J → Bool} {j : J}
    (h : ordinaryTurn ordinary spare eligible = .useOrdinary j) :
    j ∈ ordinary ∧ eligible j = true ∧
      ∀ i ∈ ordinary, eligible i = true → j ≤ i := by
  unfold ordinaryTurn at h
  split_ifs at h
  · contradiction
  · split at h
    · rename_i i he
      cases h
      have hj := Finset.mem_filter.mp (firstLabel_mem he)
      exact ⟨hj.1,hj.2,fun k hk hk' => firstLabel_le he (Finset.mem_filter.mpr ⟨hk,hk'⟩)⟩
    · split at h <;> contradiction

theorem ordinaryTurn_spare {ordinary spare : Finset J} {eligible : J → Bool} {j : J}
    (h : ordinaryTurn ordinary spare eligible = .useSpare j) :
    j ∈ spare ∧ eligible j = true ∧
      (∀ i ∈ ordinary, eligible i = false) ∧
      ∀ i ∈ spare, eligible i = true → j ≤ i := by
  unfold ordinaryTurn at h
  split_ifs at h
  · contradiction
  · split at h
    · contradiction
    · rename_i ho
      split at h
      · rename_i i he
        cases h
        have hj := Finset.mem_filter.mp (firstLabel_mem he)
        refine ⟨hj.1,hj.2,?_ ,fun i hi hi' => firstLabel_le he (Finset.mem_filter.mpr ⟨hi,hi'⟩)⟩
        intro i hi
        cases hval : eligible i with
        | false => rfl
        | true =>
          have hm := Finset.mem_filter.mpr ⟨hi,hval⟩
          rw [(firstLabel_none _).mp ho] at hm
          exact (Finset.notMem_empty _ hm).elim
      · contradiction

theorem ordinaryTurn_failed_iff (ordinary spare : Finset J) (eligible : J → Bool) :
    ordinaryTurn ordinary spare eligible = .failed ↔ ordinary.Nonempty ∧
      ∀ i ∈ ordinary ∪ spare, eligible i = false := by
  unfold ordinaryTurn
  split_ifs with h
  · simp [h]
  · have ho : ordinary.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
    have filterEmpty (S : Finset J) :
        (S.filter fun j => eligible j = true) = ∅ ↔ ∀ j ∈ S, eligible j = false := by
      constructor
      · intro he j hj
        cases he' : eligible j with
        | false => rfl
        | true =>
          have hm := Finset.mem_filter.mpr ⟨hj,he'⟩
          rw [he] at hm
          exact (Finset.notMem_empty _ hm).elim
      · intro he
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hj
        rw [he j hm] at ht
        contradiction
    cases ho' : firstLabel (ordinary.filter fun j => eligible j = true) with
    | some j =>
      simp only [OrdinaryTurn.noConfusion, false_iff]
      intro hh
      obtain ⟨hj,he⟩ := Finset.mem_filter.mp (firstLabel_mem ho')
      rw [hh.2 j (Finset.mem_union_left _ hj)] at he
      contradiction
    | none =>
      have ha := (filterEmpty ordinary).mp ((firstLabel_none _).mp ho')
      cases hs' : firstLabel (spare.filter fun j => eligible j = true) with
      | some j =>
        simp only [OrdinaryTurn.noConfusion, false_iff]
        intro hh
        obtain ⟨hj,he⟩ := Finset.mem_filter.mp (firstLabel_mem hs')
        rw [hh.2 j (Finset.mem_union_right _ hj)] at he
        contradiction
      | none =>
        have hb := (filterEmpty spare).mp ((firstLabel_none _).mp hs')
        refine iff_of_true rfl ⟨ho,?_⟩
        intro i hi
        exact (Finset.mem_union.mp hi).elim (ha i) (hb i)

end Choices

/-- Step two has an eligible residual pivot even after protected
columns have begun to move. The zero-extension map records the
remaining labels inside the original copy. -/
theorem reserve_release_pivot {K I J U : Type} [Field K] [AddCommGroup U] [Module K U]
    (H : Rows I K →ₗ[K] U) (hH : Intersecting H)
    (j : J → I) (lift : Rows J K →ₗ[K] Rows I K)
    (keep : ∀ a k, lift a (j k) = a k)
    (zeroDeleted : ∀ a i, i ∉ Set.range j → lift a i = 0)
    (a b : Rows J K) (ha : H (lift a) = 0) (hb : H (lift b) = 0)
    (hna : a ≠ 0) (hnb : b ≠ 0) : ∃ i, a i ≠ 0 ∧ b i ≠ 0 :=
  (hH.restrict j lift keep zeroDeleted) a b ha hb hna hnb

end BasisExchange.RB
