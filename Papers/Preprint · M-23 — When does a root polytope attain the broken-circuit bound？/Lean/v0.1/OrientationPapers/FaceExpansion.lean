import OrientationPapers.Positions

namespace Papers.FaceExpansion

open Papers.Layers (total total_add total_mul total_right total_zero)

def subfaces : List α → List (List α)
  | [] => [[]]
  | e :: es => subfaces es ++ (subfaces es).map (List.cons e)

theorem subface_length {J A : List α} (mem : A ∈ subfaces J) :
    A.length ≤ J.length := by
  induction J generalizing A with
  | nil => have h : A = [] := by simpa [subfaces] using mem
           simp [h]
  | cons e es ih =>
    change A ∈ subfaces es ++ (subfaces es).map (List.cons e) at mem
    rcases List.mem_append.mp mem with old | new
    · exact (ih old).trans (Nat.le_succ _)
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp new
      exact Nat.succ_le_succ (ih hB)

private theorem total_append (xs ys : List α) (f : α → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [List.cons_append, total, List.map_cons, List.sum_cons] at ih ⊢
                    rw [ih, Int.add_assoc]

private theorem total_congr {xs : List α} {f g : α → Int}
    (h : ∀ a ∈ xs, f a = g a) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have he := h a (by simp)
    have tail := ih (fun b hb => h b (by simp [hb]))
    simp only [total, List.map_cons, List.sum_cons] at tail ⊢
    rw [he, tail]

/-- The product expansion over the subfaces of one simplex, with one
factor for each vertex kept and one for each vertex omitted. -/
theorem subface_binomial (J : List α) (u v : Int) :
    total (subfaces J) (fun A => u ^ A.length * v ^ (J.length - A.length)) =
      (u + v) ^ J.length := by
  induction J with
  | nil => simp [subfaces, total]
  | cons e J ih =>
    let term := fun A : List α => u ^ A.length * v ^ (J.length - A.length)
    have old : total (subfaces J) (fun A => u ^ A.length * v ^ ((e :: J).length - A.length)) =
        total (subfaces J) (fun A => term A * v) := by
      apply total_congr
      intro A hA
      have length : (e :: J).length - A.length = J.length - A.length + 1 := by
        have := subface_length hA
        simp only [List.length_cons]
        omega
      rw [length, Int.pow_succ]
      exact (Int.mul_assoc _ _ _).symm
    have new : total ((subfaces J).map (List.cons e))
        (fun A => u ^ A.length * v ^ ((e :: J).length - A.length)) =
        total (subfaces J) (fun A => u * term A) := by
      simp only [total, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro A _
      change u ^ (A.length + 1) * v ^ (J.length + 1 - (A.length + 1)) =
        u * (u ^ A.length * v ^ (J.length - A.length))
      rw [show J.length + 1 - (A.length + 1) = J.length - A.length by omega, Int.pow_succ]
      ac_rfl
    rw [subfaces, total_append, old, new, total_right, total_mul]
    change total (subfaces J) _ * v + u * total (subfaces J) _ = _
    rw [ih, Int.pow_succ, Int.mul_add]
    ac_rfl

/-- The per-face expansion in the proof of (eq:ball), in the variable
x = t - 1. The alternating sign of the original face is factored out. -/
theorem signed_subface_expansion (J : List α) (d : Nat) (h : J.length ≤ d) (x : Int) :
    (1 + x) ^ J.length * (-x) ^ (d - J.length) =
      (-1 : Int) ^ (d - J.length) *
        total (subfaces J) (fun A => x ^ (d - A.length)) := by
  have hx : total (subfaces J) (fun A => x ^ (d - A.length)) =
      total (subfaces J) (fun A => 1 ^ A.length * x ^ (J.length - A.length)) *
        x ^ (d - J.length) := by
    rw [← total_right]
    apply total_congr
    intro A hA
    have len := subface_length hA
    have split : d - A.length = (J.length - A.length) + (d - J.length) := by omega
    rw [split, Int.pow_add]
    simp
  rw [hx, subface_binomial]
  rw [show -x = (-1 : Int) * x by simp, Int.mul_pow]
  ac_rfl

theorem subface_vertices {J A : List α} (h : A ∈ subfaces J) :
    ∀ a ∈ A, a ∈ J := by
  induction J generalizing A with
  | nil =>
    have eq : A = [] := by simpa [subfaces] using h
    simp [eq]
  | cons x J ih =>
    intro a ha
    change A ∈ subfaces J ++ (subfaces J).map (List.cons x) at h
    rcases List.mem_append.mp h with old | added
    · exact List.mem_cons_of_mem _ (ih old a ha)
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp added
      exact (List.mem_cons.mp ha).elim
        (fun e => List.mem_cons.mpr (.inl e))
        (fun e => List.mem_cons_of_mem _ (ih hB a e))

theorem subfaces_nodup [DecidableEq α] {J : List α} (nd : J.Nodup) :
    (subfaces J).Nodup := by
  induction J with
  | nil => simp [subfaces]
  | cons x J ih =>
    obtain ⟨no, unique⟩ := List.nodup_cons.mp nd
    have tail := ih unique
    rw [subfaces]
    refine Papers.Graph.append_nd _ _ tail
      (Papers.Layers.map_unique _ _ tail (fun a _ b _ eq => (List.cons.inj eq).2)) ?_
    intro A old added
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp added
    exact no (subface_vertices old x (List.mem_cons_self))

private theorem total_delta [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (a : α) (g : α → Int) :
    total xs (fun z => if z = a then g z else 0) = if a ∈ xs then g a else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨no, tail⟩ := List.nodup_cons.mp nd
    by_cases eq : x = a
    · subst x
      simp [total, show (xs.map (fun z => if z = a then g z else 0)).sum = 0 by
        simpa [total, no] using ih tail]
    · have ne : a ≠ x := Ne.symm eq
      simpa [total, eq, ne] using ih tail

/-- Insert zero terms for the ambient face list. -/
private theorem total_extend [DecidableEq α] (xs ys : List α)
    (ndX : xs.Nodup) (ndY : ys.Nodup) (sub : ∀ a ∈ xs, a ∈ ys)
    (g : α → Int) :
    total xs g = total ys (fun y => if y ∈ xs then g y else 0) := by
  calc
    _ = total xs (fun x => total ys (fun y => if x = y then g y else 0)) := by
      apply total_congr
      intro x hx
      have eq := total_delta ys ndY x g
      simp only [if_pos (sub x hx)] at eq
      simpa only [eq_comm] using eq.symm
    _ = total ys (fun y => total xs (fun x => if x = y then g y else 0)) :=
      Papers.Layers.commute xs ys _
    _ = _ := by
      apply total_congr
      intro y hy
      simpa using total_delta xs ndX y (fun _ => g y)

/-- The last equality of (eq:ball) from the link Euler identity. Face
lists use a common vertex ordering, so each subface occurs once. -/
theorem radial_face_sum [DecidableEq α] (faces : List (List α)) (d : Nat)
    (nd : faces.Nodup) (simplex : ∀ J ∈ faces, J.Nodup)
    (dimensions : ∀ J ∈ faces, J.length ≤ d)
    (closed : ∀ J ∈ faces, ∀ A ∈ subfaces J, A ∈ faces)
    (boundary : List α → Bool)
    (link : ∀ A ∈ faces,
      total faces (fun J => if A ∈ subfaces J then (-1 : Int) ^ (d - J.length) else 0) =
        if boundary A then 0 else 1)
    (x : Int) :
    total faces (fun J => (1 + x) ^ J.length * (-x) ^ (d - J.length)) =
      total faces (fun A => if boundary A then 0 else x ^ (d - A.length)) := by
  let weight := fun J : List α => (-1 : Int) ^ (d - J.length)
  let term := fun A : List α => x ^ (d - A.length)
  let contribution := fun J A =>
    if A ∈ subfaces J then weight J * term A else 0
  calc
    _ = total faces (fun J => total faces (contribution J)) := by
      apply total_congr
      intro J hJ
      rw [signed_subface_expansion J d (dimensions J hJ)]
      change weight J * total (subfaces J) term = _
      rw [← total_mul]
      exact total_extend (subfaces J) faces (subfaces_nodup (simplex J hJ))
        nd (closed J hJ) (fun A => weight J * term A)
    _ = total faces (fun A => total faces (fun J => contribution J A)) :=
      Papers.Layers.commute faces faces contribution
    _ = _ := by
      apply total_congr
      intro A hA
      have factor :
          total faces (fun J => contribution J A) =
            total faces (fun J => if A ∈ subfaces J then weight J else 0) * term A := by
        rw [← total_right]
        apply total_congr
        intro J _
        by_cases h : A ∈ subfaces J <;> simp [contribution, h]
      rw [factor, show total faces
        (fun J => if A ∈ subfaces J then weight J else 0) = (if boundary A then 0 else 1)
        from link A hA]
      cases h : boundary A <;> simp [h, term]

end Papers.FaceExpansion
