import OrientationPapers.StressChase
import OrientationPapers.KoszulMonomials

namespace Papers.StressChase

/-- Exactness of the quotient in augmented degree zero follows from
exactness of the middle complex and degreewise surjectivity. -/
theorem exact_right_zero {A B C : Chain} (seq : ShortExact A B C)
    (middle : ExactAt B 0) : ExactAt C 0 := by
  intro c
  obtain ⟨b, hb⟩ := seq.onto 0 c
  obtain ⟨v, hv⟩ := middle b
  refine ⟨seq.project.toFun 1 v, ?_⟩
  rw [seq.project.comm, hv, hb]

/-- Lift a relative cycle to the absolute chains, then subtract a
boundary lift from the subcomplex to make the lift a cycle. -/
theorem exact_right {A B C : Chain} (seq : ShortExact A B C) (j : Nat)
    (middle : ExactAt B (j+1)) (left : ExactAt A j) : ExactAt C (j+1) := by
  intro z closed
  obtain ⟨b, hb⟩ := seq.onto (j+1) z
  have projects : seq.project.toFun j (B.d j b) = C.zero j := by
    rw [← seq.project.comm, hb, closed]
  obtain ⟨a, ha⟩ := (seq.kernel j _).mp projects
  have correction : ∃ a', A.d j a' = a := by
    cases j with
    | zero => exact left a
    | succ j =>
      have cycle : A.d j a = A.zero j := by
        apply seq.inj j
        rw [← seq.inject.comm, ha, B.d_sq, seq.inject.zero]
      exact left a cycle
  obtain ⟨a', ha'⟩ := correction
  let b' := B.sub (j+1) b (seq.inject.toFun (j+1) a')
  have closed' : B.d j b' = B.zero j := by
    rw [b', B.d_sub, seq.inject.comm, ha', ha, B.sub_self]
  obtain ⟨lift, hlift⟩ := middle b' closed'
  have removed : seq.project.toFun (j+1) (seq.inject.toFun (j+1) a') = C.zero (j+1) :=
    (seq.kernel (j+1) _).mpr ⟨a', rfl⟩
  refine ⟨seq.project.toFun (j+2) lift, ?_⟩
  rw [seq.project.comm, hlift, b', seq.project.sub, removed, C.sub_zero, hb]

/-- Relative link homology vanishes strictly below the top augmented
degree when the absolute link has dimension one larger than the
boundary link. This uses the shifted, cardinality-based degrees. -/
theorem relative_link_vanishes {boundary absolute relative : Chain}
    (seq : ShortExact boundary absolute relative) (d : Nat)
    (absoluteCM : ∀ j < d, ExactAt absolute j)
    (boundaryCM : ∀ j, j+1 < d → ExactAt boundary j) :
    ∀ j < d, ExactAt relative j := by
  intro j hj
  cases j with
  | zero => exact exact_right_zero seq (absoluteCM _ hj)
  | succ j => exact exact_right seq j (absoluteCM _ hj) (boundaryCM _ hj)

/-- A Koszul monomial of support A contributes the relative augmented
link with the degree shifted by the size of A. The below-top range is
preserved under exactly this shift. -/
theorem supported_relative_link {boundary absolute relative : Chain}
    (seq : ShortExact boundary absolute relative) (d support : Nat)
    (absoluteCM : ∀ j, j+support < d → ExactAt absolute j)
    (boundaryCM : ∀ j, j+1+support < d → ExactAt boundary j) :
    ∀ j, j+support < d → ExactAt relative j := by
  intro j bound
  apply relative_link_vanishes seq (d-support)
  · intro k hk
    exact absoluteCM k (by omega)
  · intro k hk
    exact boundaryCM k (by omega)
  · omega

/-- Euler telescoping for the ranks of a complex exact below its top
degree. The entries of images give the rank–nullity equations at all
lower degrees. -/
theorem euler_rank_telescoping (rank boundary : Nat → Int) (top : Nat)
    (bottom : boundary 0 = 0)
    (exactRank : ∀ j < top, rank j = boundary j + boundary (j+1)) :
    (List.range top |>.map (fun j => ((-1 : Int)^(top-j)) * rank j)).sum = -boundary top := by
  induction top with
  | zero => simp [bottom]
  | succ t ih =>
    have lower := ih (fun j hj => exactRank j (by omega))
    have power (j : Nat) (hj : j ∈ List.range t) :
        (-1 : Int)^(t+1-j) = -((-1 : Int)^(t-j)) := by
      have hj' := List.mem_range.mp hj
      rw [show t+1-j = (t-j)+1 by omega, Int.pow_succ, Int.mul_neg, Int.mul_one]
    have signChange (xs : List Nat) (inside : ∀ j ∈ xs, j ∈ List.range t) :
        (xs.map fun j => ((-1 : Int)^(t+1-j)) * rank j).sum =
          - (xs.map fun j => ((-1 : Int)^(t-j)) * rank j).sum := by
      induction xs with
      | nil => simp
      | cons j xs step =>
        simp only [List.map_cons, List.sum_cons]
        rw [power j (inside j List.mem_cons_self),
          step (fun k hk => inside k (List.mem_cons_of_mem _ hk)), Int.neg_mul]
        omega
    rw [List.range_succ, List.map_append, List.sum_append,
      signChange _ (fun _ => id), lower]
    simp only [List.map_singleton, List.sum_singleton,
      show t+1-t = 1 by omega, Int.pow_one, Int.neg_mul, Int.one_mul,
      exactRank t (Nat.lt_succ_self _)]
    omega

theorem rank_top_kernel (rank boundary : Nat → Int) (top : Nat) (kernel : Int)
    (h0 : boundary 0 = 0)
    (exactRank : ∀ j < top, rank j = boundary j + boundary (j+1))
    (topRank : rank top = boundary top + kernel) :
    (List.range (top+1) |>.map (fun j => ((-1 : Int)^(top-j)) * rank j)).sum = kernel := by
  rw [List.range_succ, List.map_append, List.sum_append,
    euler_rank_telescoping rank boundary top h0 exactRank]
  simp [topRank]
  omega

end Papers.StressChase
