import PmrLogGap.AffineWireTrack

namespace PmrLogGap.Affine

variable {X : Type*} {adj : X → X → Prop}

/-- A bridge between two sides is crossed exactly once by a simple
path between the sides, with all positions on the expected side
before and after the crossing. -/
theorem simple_path_bridge {n : ℕ} (P : SimpleTrack adj n) (side : X → Bool)
    (left right : X) (hl : side left = false) (hr : side right = true)
    (hStart : side (P.at 0) = false) (hEnd : side (P.at n) = true)
    (hBridge : ∀ x y, adj x y → side x ≠ side y →
      (x=left ∧ y=right) ∨ (x=right ∧ y=left)) :
    ∃ k < n, P.at k=left ∧ P.at (k+1)=right ∧
      (∀ i ≤ k, side (P.at i)=false) ∧ (∀ i ≤ n, k<i → side (P.at i)=true) := by
  classical
  have h : ∃ i, i ≤ n ∧ side (P.at i)=true := ⟨n,le_rfl,hEnd⟩
  let j := Nat.find h
  obtain ⟨hj,hOne⟩ := Nat.find_spec h
  have hjp : 0 < j := by
    by_contra h
    have hEq : j=0 := by omega
    rw [hEq,hStart] at hOne
    contradiction
  let k := j-1
  have hjk : k+1 = j := by dsimp [k]; omega
  have hBefore (i : ℕ) (hi : i ≤ k) : side (P.at i)=false := by
    by_contra hh
    have hTrue : side (P.at i)=true := Bool.eq_true_of_not_eq_false hh
    have hm : j ≤ i := Nat.find_min' h ⟨by omega,hTrue⟩
    omega
  have hLeft : side (P.at k)=false := hBefore k le_rfl
  have hRight : side (P.at (k+1))=true := hjk.symm ▸ hOne
  have hne : side (P.at k) ≠ side (P.at (k+1)) := by rw [hLeft,hRight]; decide
  obtain ⟨hlef,hrig⟩ : P.at k=left ∧ P.at (k+1)=right := by
    rcases hBridge _ _ (P.step k (by omega)) hne with h | h
    · exact h
    · have hh := congrArg side h.1
      rw [hLeft,hr] at hh
      contradiction
  have hAfter (i : ℕ) (hi : i ≤ n) (hk : k<i) : side (P.at i)=true := by
    induction i, (show j ≤ i by omega) using Nat.le_induction with
    | base => exact hOne
    | succ i hji ih =>
      have hOld := ih (by omega) (by omega)
      by_contra h'
      have hNew : side (P.at (i+1))=false := Bool.eq_false_of_not_eq_true h'
      have hne : side (P.at i) ≠ side (P.at (i+1)) := by rw [hOld,hNew]; decide
      rcases hBridge _ _ (P.step i (by omega)) hne with h | h
      · have he := congrArg side h.1
        rw [hOld,hl] at he
        contradiction
      · have he := P.injectiveOn (i+1) k hi (by omega) (h.2.trans hlef.symm)
        omega
  exact ⟨k,by omega,hlef,hrig,hBefore,hAfter⟩

/-- The separator cuts of a series have nested prefixes. Their
bridge occurrences on any simple end-to-end path consequently
occur in exactly the block order. -/
theorem series_bridge_order {n m : ℕ} (P : SimpleTrack adj n)
    (side : Fin m → X → Bool) (left right : Fin m → X)
    (hLeft : ∀ j, side j (left j) = false) (hRight : ∀ j, side j (right j) = true)
    (hStart : ∀ j, side j (P.at 0) = false) (hEnd : ∀ j, side j (P.at n) = true)
    (hBridge : ∀ j x y, adj x y → side j x ≠ side j y →
      (x=left j ∧ y=right j) ∨ (x=right j ∧ y=left j))
    (hNested : ∀ i j, i < j → side j (left i) = false ∧ side j (right i) = false) :
    ∃ k : Fin m → ℕ, StrictMono k ∧ ∀ j,
      k j < n ∧ P.at (k j)=left j ∧ P.at (k j+1)=right j ∧
        (∀ i ≤ k j, side j (P.at i)=false) ∧
        (∀ i ≤ n, k j<i → side j (P.at i)=true) := by
  classical
  have h (j : Fin m) := simple_path_bridge P (side j) (left j) (right j)
    (hLeft j) (hRight j) (hStart j) (hEnd j) (hBridge j)
  choose k hk using h
  refine ⟨k,?_,hk⟩
  intro i j hij
  have hEnd' : side j (P.at (k i+1))=false := by
    rw [(hk i).2.2.1]
    exact (hNested i j hij).2
  by_contra he
  have hAfter := (hk j).2.2.2.2 (k i+1) (by have := (hk i).1; omega) (by omega)
  rw [hEnd'] at hAfter
  contradiction

end PmrLogGap.Affine
