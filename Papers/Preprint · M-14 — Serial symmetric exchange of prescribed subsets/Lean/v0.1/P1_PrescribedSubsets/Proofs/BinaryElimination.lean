import P1_PrescribedSubsets.Proofs.TripleTests

/-! A coordinate elimination procedure for the span tests of Appendix A. -/
namespace BasisExchange.P1.BinaryTypes

open Set Submodule

abbrev BitRow (n : ℕ) := Fin n → F

def dropFirst {n : ℕ} : BitRow (n+1) →ₗ[F] BitRow n :=
  LinearMap.pi fun j => LinearMap.proj j.succ

def clearFirst {n : ℕ} (b : BitRow (n+1)) : BitRow (n+1) →ₗ[F] BitRow (n+1) :=
  LinearMap.id - (LinearMap.proj 0).smulRight b

def pivotRow {n : ℕ} : List (BitRow (n+1)) → Option (BitRow (n+1))
  | [] => none
  | b :: rest => if b 0 = 0 then pivotRow rest else some b

theorem pivotRow_none {n : ℕ} {rows : List (BitRow (n+1))} (h : pivotRow rows = none) :
    ∀ b ∈ rows, b 0 = 0 := by
  induction rows with
  | nil => simp
  | cons p rest ih =>
    by_cases hp : p 0 = 0
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hp
      · exact ih (by simpa [pivotRow,hp] using h) b hb
    · simp [pivotRow,hp] at h

theorem pivotRow_some {n : ℕ} {rows : List (BitRow (n+1))} {b : BitRow (n+1)}
    (h : pivotRow rows = some b) : b ∈ rows ∧ b 0 = 1 := by
  induction rows with
  | nil => simp [pivotRow] at h
  | cons p rest ih =>
    by_cases hp : p 0 = 0
    · obtain ⟨hm,h₁⟩ := ih (by simpa [pivotRow,hp] using h)
      exact ⟨List.mem_cons_of_mem _ hm,h₁⟩
    · have he : p = b := by simpa [pivotRow,hp] using h
      subst b
      exact ⟨List.mem_cons_self,(FiveTrades.binary_nonzero_iff_one _).mp hp⟩

private def rowSet {n : ℕ} (rows : List (BitRow n)) : Set (BitRow n) := {b | b ∈ rows}

private theorem rowSet_map {m n : ℕ} (T : BitRow m →ₗ[F] BitRow n) (rows : List (BitRow m)) :
    rowSet (rows.map T) = T '' rowSet rows := by
  ext b
  exact List.mem_map

private theorem image_span_iff {m n : ℕ} (T : BitRow m →ₗ[F] BitRow n)
    (rows : List (BitRow m)) (w : BitRow n) :
    w ∈ span F (rowSet (rows.map T)) ↔ ∃ z ∈ span F (rowSet rows), T z = w := by
  rw [rowSet_map, ← Submodule.map_span]
  rfl

private theorem all_first_zero {n : ℕ} {rows : List (BitRow (n+1))}
    (hrows : ∀ b ∈ rows, b 0 = 0) {w : BitRow (n+1)} (hw : w ∈ span F (rowSet rows)) :
    w 0 = 0 := by
  have hle : span F (rowSet rows) ≤ LinearMap.ker (LinearMap.proj 0) :=
    span_le.mpr (fun _ hb => hrows _ hb)
  exact hle hw

private theorem span_dropFirst_iff {n : ℕ} {rows : List (BitRow (n+1))}
    (hrows : ∀ b ∈ rows, b 0 = 0) (w : BitRow (n+1)) :
    w ∈ span F (rowSet rows) ↔ w 0 = 0 ∧ dropFirst w ∈ span F (rowSet (rows.map dropFirst)) := by
  rw [image_span_iff]
  constructor
  · exact fun hw => ⟨all_first_zero hrows hw,w,hw,rfl⟩
  · rintro ⟨hw,z,hz,he⟩
    have hwz : w = z := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hw.trans (all_first_zero hrows hz).symm
      · exact (congrFun he j).symm
    exact hwz.symm ▸ hz

private theorem span_clearFirst_iff {n : ℕ} {rows : List (BitRow (n+1))}
    {b : BitRow (n+1)} (hb : b ∈ rows) (w : BitRow (n+1)) :
    w ∈ span F (rowSet rows) ↔ clearFirst b w ∈ span F (rowSet (rows.map (clearFirst b))) := by
  rw [image_span_iff]
  constructor
  · exact fun h => ⟨w,h,rfl⟩
  · rintro ⟨z,hz,he⟩
    change z - z 0 • b = w - w 0 • b at he
    have heq : w = z + (w 0 - z 0) • b := by
      have hh := congrArg (fun v : BitRow (n+1) => v + w 0 • b) he
      rw [sub_add_cancel] at hh
      rw [← hh, sub_smul]
      abel
    rw [heq]
    exact add_mem hz (Submodule.smul_mem _ _ (subset_span hb))

private theorem cleared_first {n : ℕ} {b : BitRow (n+1)} (hb : b 0 = 1)
    (w : BitRow (n+1)) : clearFirst b w 0 = 0 := by
  change w 0 - w 0 * b 0 = 0
  rw [hb,mul_one,sub_self]

/-- Eliminate one coordinate at a time, with no enumeration of
coefficient vectors. The recursive call has one fewer coordinate. -/
def spanTest : (n : ℕ) → List (BitRow n) → BitRow n → Bool
  | 0, _, _ => true
  | n+1, rows, w =>
    match pivotRow rows with
    | none => decide (w 0 = 0) && spanTest n (rows.map dropFirst) (dropFirst w)
    | some b =>
      spanTest n ((rows.map (clearFirst b)).map dropFirst) (dropFirst (clearFirst b w))

theorem spanTest_iff (n : ℕ) (rows : List (BitRow n)) (w : BitRow n) :
    spanTest n rows w = true ↔ w ∈ span F (rowSet rows) := by
  induction n generalizing rows w with
  | zero =>
    have he : w = 0 := by funext i; exact Fin.elim0 i
    simp [spanTest,he]
  | succ n ih =>
    cases hp : pivotRow rows with
    | none =>
      simp only [spanTest,hp,Bool.and_eq_true,decide_eq_true_eq,ih]
      exact (span_dropFirst_iff (pivotRow_none hp) w).symm
    | some b =>
      obtain ⟨hb,h₁⟩ := pivotRow_some hp
      have hzero : ∀ z ∈ rows.map (clearFirst b), z 0 = 0 := by
        intro z hz
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
        exact cleared_first h₁ u
      rw [spanTest,hp,ih,span_clearFirst_iff hb,span_dropFirst_iff hzero]
      simp only [cleared_first h₁, true_and]

end BasisExchange.P1.BinaryTypes
