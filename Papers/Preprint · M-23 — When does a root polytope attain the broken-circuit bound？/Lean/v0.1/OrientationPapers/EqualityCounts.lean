import OrientationPapers.FaceExpansion

namespace Papers.EqualityCounts

open Papers.Layers (total)

def relativeFaceValue (d : Nat) (faces : List (List E)) (t : Int) : Int :=
  total faces (fun J => (t - 1) ^ (d - J.length))

/-- H(1) counts only faces of full rank. -/
theorem relativeFaceValue_one (d : Nat) (faces : List (List E))
    (dimension : ∀ J ∈ faces, J.length ≤ d) :
    relativeFaceValue d faces 1 =
      (faces.countP (fun J => decide (J.length = d)) : Int) := by
  induction faces with
  | nil => rfl
  | cons J rest ih =>
    have h := dimension J List.mem_cons_self
    have tail := ih (fun T hT => dimension T (List.mem_cons_of_mem _ hT))
    change (1 - 1) ^ (d - J.length) + relativeFaceValue d rest 1 =
      ((List.countP (fun T => decide (T.length = d)) (J :: rest) : Nat) : Int)
    rw [tail]
    by_cases eq : J.length = d
    · simp [eq, List.countP_cons, Int.add_comm]
    · have positive : 0 < d - J.length := by omega
      simp [eq, List.countP_cons, zero_pow (Nat.ne_of_gt positive)]

/-- Coefficientwise inequality and equality of the totals imply
coefficientwise equality. -/
theorem coefficients_eq_of_sum (p q : List Int) (le : List.Forall₂ (· ≤ ·) p q)
    (total : p.sum = q.sum) : p = q := by
  induction le with
  | nil => rfl
  | @cons a b p q head tail ih =>
    have sums : p.sum ≤ q.sum := by
      induction tail with
      | nil => simp
      | @cons c d ps qs hc hd hsum =>
        simp only [List.sum_cons]
        omega
    simp only [List.sum_cons] at total
    have eq : a = b := by omega
    have same : p.sum = q.sum := by omega
    rw [eq, ih same]

theorem fan_equalities_iff_counts
    (fan ordinaryNBC boundaryFan boundaryNBC : List Int) (facetFan facetNBC : Int)
    (ordinary : List.Forall₂ (· ≤ ·) fan ordinaryNBC)
    (relative : List.Forall₂ (· ≤ ·) boundaryFan boundaryNBC)
    (totals : fan.sum = facetFan ∧ ordinaryNBC.sum = facetNBC ∧
      boundaryFan.sum = facetFan ∧ boundaryNBC.sum = facetNBC) :
    (fan = ordinaryNBC ↔ facetFan = facetNBC) ∧
      (boundaryFan = boundaryNBC ↔ facetFan = facetNBC) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := totals
  exact ⟨⟨fun eq => h₁.symm.trans ((congrArg List.sum eq).trans h₂),
      fun eq => coefficients_eq_of_sum _ _ ordinary (h₁.trans (eq.trans h₂.symm))⟩,
    ⟨fun eq => h₃.symm.trans ((congrArg List.sum eq).trans h₄),
      fun eq => coefficients_eq_of_sum _ _ relative (h₃.trans (eq.trans h₄.symm))⟩⟩

end Papers.EqualityCounts
