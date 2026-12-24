import OrientationPapers.RadonIntersection

namespace Papers.GenericFanPoints

def linearForm : (n : Nat) → (Fin n → Int) → (Fin n → Int) → Int
  | 0, _, _ => 0
  | n+1, a, x => a 0 * x 0 + linearForm n (fun j => a j.succ) (fun j => x j.succ)

private theorem abs_le_list_sum (xs : List E) (f : E → Nat) (x : E) (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hx
  | cons j xs ih =>
    rcases List.mem_cons.mp hx with rfl | tail
    · simp
    · have h := ih tail
      simp only [List.map_cons, List.sum_cons]
      omega

/-- A finite list of nonzero affine hyperplanes misses a positive
integer grid point. Eliminate the first coordinate from the zero-head
walls, then choose it larger than every remaining residual magnitude. -/
theorem positive_avoids_affine : ∀ n (walls : List ((Fin n → Int) × Int)),
    (∀ w ∈ walls, w.2 ≠ 0 ∨ ∃ j, w.1 j ≠ 0) →
    ∃ x : Fin n → Int, (∀ j, 0 < x j) ∧
      ∀ w ∈ walls, linearForm n w.1 x + w.2 ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro walls nonzero
    refine ⟨Fin.elim0, Fin.elim0, ?_⟩
    intro w hw
    rcases nonzero w hw with h | ⟨j, hj⟩
    · simpa [linearForm] using h
    · exact Fin.elim0 j
  | succ n ih =>
    intro walls nonzero
    let tail (w : (Fin (n+1) → Int) × Int) : (Fin n → Int) × Int :=
      (fun j => w.1 j.succ, w.2)
    let retained := (walls.filter (fun w => decide (w.1 0 = 0))).map tail
    have nonzeroTail (w : (Fin n → Int) × Int) (mem : w ∈ retained) :
        w.2 ≠ 0 ∨ ∃ j, w.1 j ≠ 0 := by
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp mem
      have h := List.mem_filter.mp hold
      have zero : old.1 0 = 0 := by simpa using h.2
      rcases nonzero old h.1 with c | ⟨j, hj⟩
      · exact Or.inl c
      · cases j using Fin.cases with
        | zero => exact (hj zero).elim
        | succ j => exact Or.inr ⟨j, hj⟩
    obtain ⟨y, yp, avoids⟩ := ih retained nonzeroTail
    let residue (w : (Fin (n+1) → Int) × Int) := linearForm n (fun j => w.1 j.succ) y + w.2
    let bound : Nat := (walls.map (fun w => (residue w).natAbs)).sum + 1
    let x := Fin.cases (bound : Int) y
    have bp : 0 < (bound : Int) := by have : 0 < bound := Nat.zero_lt_succ _; omega
    refine ⟨x, ?_, ?_⟩
    · intro j
      cases j using Fin.cases
      · exact bp
      · exact yp _
    · intro w hw zero
      change w.1 0 * (bound : Int) + linearForm n (fun j => w.1 j.succ) y + w.2 = 0 at zero
      have eq : w.1 0 * (bound : Int) + residue w = 0 := by unfold residue; omega
      by_cases head : w.1 0 = 0
      · have present : tail w ∈ retained := List.mem_map.mpr
          ⟨w, List.mem_filter.mpr ⟨hw, by simp [head]⟩, rfl⟩
        rw [head, Int.zero_mul, Int.zero_add] at eq
        exact avoids (tail w) present eq
      · have size := abs_le_list_sum walls (fun w => (residue w).natAbs) w hw
        have prod : (w.1 0).natAbs * bound = (residue w).natAbs := by
          have neg : w.1 0 * (bound : Int) = -residue w := by omega
          simpa [Int.natAbs_mul] using congrArg Int.natAbs neg
        have headPos : 1 ≤ (w.1 0).natAbs := Int.natAbs_pos.mpr head
        have compare := Nat.mul_le_mul_right bound headPos
        rw [Nat.one_mul, prod] at compare
        unfold bound at compare
        omega

theorem positive_avoids_linear (n : Nat) (walls : List (Fin n → Int))
    (nonzero : ∀ w ∈ walls, ∃ j, w j ≠ 0) :
    ∃ x : Fin n → Int, (∀ j, 0 < x j) ∧ ∀ w ∈ walls, linearForm n w x ≠ 0 := by
  obtain ⟨x, hp, avoid⟩ := positive_avoids_affine n (walls.map (fun w => (w, (0 : Int))))
    (fun w hw => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
      exact Or.inr (nonzero a ha))
  exact ⟨x, hp, fun w hw => by simpa using avoid (w,0) (List.mem_map.mpr ⟨w,hw,rfl⟩)⟩

private theorem private_indicator_sum {E : Type} [DecidableEq E] (faces : List E)
    (nd : faces.Nodup) (i : E) (hi : i ∈ faces) (coef value : E → Int) (sign : Int)
    (atI : value i = sign) (offI : ∀ j ∈ faces, j ≠ i → value j = 0) :
    (faces.map fun j => coef j * value j).sum = coef i * sign := by
  have values : (faces.map fun j => coef j * value j) =
      faces.map (fun j => Papers.RadonSupport.delta i sign j * coef j) := by
    apply List.map_congr_left
    intro j hj
    by_cases eq : j = i
    · subst j; simp [Papers.RadonSupport.delta, atI, Int.mul_comm]
    · simp [Papers.RadonSupport.delta, eq, offI j hj eq]
  rw [values]
  have h := Papers.RadonSupport.evaluation_single faces nd (fun j (_ : Nat) => coef j) i hi sign 0
  simpa only [Papers.RadonSupport.evaluation, Int.mul_comm] using h

/-- Relative independence of signed indicators. The private test
point can be chosen away from finitely many proper walls by the
positive-grid lemma. At that point every boundary-span indicator is
zero, so a relative relation forces the tested coefficient to vanish. -/
theorem relative_indicator_independence {E B Point : Type} [DecidableEq E]
    (faces : List E) (nd : faces.Nodup) (boundary : List B)
    (F : E → Point → Int) (L : B → Point → Int)
    (privatePoint : ∀ i ∈ faces, ∃ p : Point, F i p ≠ 0 ∧
      (∀ j ∈ faces, j ≠ i → F j p = 0) ∧ (∀ j ∈ boundary, L j p = 0))
    (a : E → Int) (c : B → Int)
    (relation : ∀ p, (faces.map fun i => a i*F i p).sum =
      (boundary.map fun j => c j*L j p).sum)
    (i : E) (hi : i ∈ faces) : a i = 0 := by
  obtain ⟨p, nonzero, none, edge⟩ := privatePoint i hi
  have h := relation p
  have zeros : (boundary.map fun j => c j * L j p).sum = 0 := by
    have eq : (boundary.map fun j => c j * L j p) = boundary.map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro j hj
      simp [edge j hj]
    rw [eq]
    induction boundary with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [private_indicator_sum faces nd i hi a (fun j => F j p) (F i p) rfl none, zeros] at h
  exact (Int.mul_eq_zero.mp h).resolve_right nonzero

end Papers.GenericFanPoints
