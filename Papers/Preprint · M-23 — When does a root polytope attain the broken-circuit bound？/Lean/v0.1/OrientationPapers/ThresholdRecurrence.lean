import OrientationPapers.EhrhartCoefficients

namespace Papers.EhrhartCoefficients

open GraphSupportRule

/-- The enumerator keeps only the current distinct net vectors. It
does not carry all previous arc multisets into the next ball. -/
def nextVectors (n : Nat) (base : List (Fin n → Int)) (arcs : List (Circulation.Arc (Fin n))) :
    List (Fin n → Int) :=
  uniqueNets n (base ++ base.flatMap (fun row => arcs.map
    (fun a i => row i+Circulation.incidence a i)))

def compressedBall (n : Nat) (arcs : List (Circulation.Arc (Fin n))) :
    Nat → List (Fin n → Int)
  | 0 => [fun _ => 0]
  | j+1 => nextVectors n (compressedBall n arcs j) arcs

theorem compressedBall_correct (n : Nat) (D : Orientation (Fin n)) (e : Enumeration (Label D))
    (j : ℕ) (v : Fin n → Int) :
    v ∈ compressedBall n D.arcs j ↔ integralBall D e j v := by
  induction j generalizing v with
  | zero => simpa [compressedBall] using (integralBall_zero D e v).symm
  | succ j ih =>
    rw [compressedBall, nextVectors, uniqueNets_mem, List.mem_append, ih, integralBall_successor]
    apply or_congr_right
    intro _
    constructor
    · intro h
      obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp h
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp ht
      exact ⟨u, ⟨a,ha⟩, (ih _).mp hu, eq.symm⟩
    · rintro ⟨u,a,hu,rfl⟩
      exact List.mem_flatMap.mpr ⟨u, (ih _).mpr hu, List.mem_map.mpr ⟨a.val,a.property,rfl⟩⟩

theorem compressedBall_nodup (n : Nat) (arcs : List (Circulation.Arc (Fin n))) (j : ℕ) :
    (compressedBall n arcs j).Nodup := by
  cases j
  · simp [compressedBall]
  · exact uniqueNets_nodup _ _

private theorem length_unique_of_members {E : Type} (xs ys : List E)
    (hx : xs.Nodup) (hy : ys.Nodup) (same : ∀ z, z ∈ xs ↔ z ∈ ys) :
    xs.length = ys.length := by
  classical
  exact Nat.le_antisymm (Graph.subset_len xs ys hx (fun z => (same z).mp))
    (Graph.subset_len ys xs hy (fun z => (same z).mpr))

theorem compressedBall_count (n : Nat) (D : Orientation (Fin n)) (e : Enumeration (Label D))
    (j : Nat) : (compressedBall n D.arcs j).length = ballCount n D e j := by
  obtain ⟨pts, distinct, count, members⟩ := ballCount_representation n D e j
  rw [← count]
  exact length_unique_of_members _ _ (compressedBall_nodup _ _ _) distinct
    (fun v => (compressedBall_correct n D e j v).trans (members v).symm)

def orientationProfile (n : Nat) (arcs : List (Circulation.Arc (Fin n))) (i : Nat) : Int :=
  numerator n (fun j => (compressedBall n arcs j).length) i

theorem orientationProfile_correct (n : Nat) (D : Orientation (Fin n))
    (e : Enumeration (Label D)) (i : Nat) :
    orientationProfile n D.arcs i = numerator n (fun j => ballCount n D e j) i := by
  unfold orientationProfile
  simp only [compressedBall_count n D e]

def coordinateMax (n : ℕ) (profiles : List (Nat → Int)) : List Int :=
  (List.range n).map fun i => (profiles.map (fun p => p i)).foldl max 0

private theorem foldl_max_ge (xs : List Int) (b x : Int) (mem : x ∈ xs) :
    x ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => simp at mem
  | cons a rest ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · have growth (ys : List Int) (c : Int) : c ≤ ys.foldl max c := by
        induction ys generalizing c with
        | nil => exact le_rfl
        | cons x ys ih =>
          exact (Int.le_max_left _ _).trans (ih (max c x))
      exact (Int.le_max_right _ _).trans (growth _ _)
    · exact ih _ tail

private theorem foldl_max_le (xs : List Int) (b x : Int) (base : b ≤ x)
    (elem : ∀ y ∈ xs, y ≤ x) : xs.foldl max b ≤ x := by
  induction xs generalizing b with
  | nil => exact base
  | cons a rest ih =>
    exact ih _ (max_le base (elem _ List.mem_cons_self))
      (fun y hy => elem _ (List.mem_cons_of_mem _ hy))

/-- The finite maximum-vector test is equivalent to an actual
coefficientwise greatest element, provided the truncated vectors
are nonnegative and have zero coefficients above the recorded range. -/
theorem finite_greatest_test (n : ℕ) (profiles : List (Nat → Int))
    (positive : ∀ p ∈ profiles, ∀ i < n, 0 ≤ p i)
    (degree : ∀ p ∈ profiles, ∀ i ≥ n, p i=0) :
    (∃ p ∈ profiles, (List.range n).map p = coordinateMax n profiles) ↔
      ∃ p ∈ profiles, ∀ q ∈ profiles, ∀ i, q i ≤ p i := by
  constructor
  · rintro ⟨p,hp,eq⟩
    refine ⟨p,hp,fun q hq i => ?_⟩
    by_cases low : i < n
    · have congr := congrArg (fun l : List Int => l[i]?) eq
      simp only [coordinateMax, List.getElem?_map, List.getElem?_range, if_pos low, Option.map_some,
        Option.some.injEq] at congr
      rw [congr]
      exact foldl_max_ge _ _ _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
    · rw [degree p hp i (by omega), degree q hq i (by omega)]
  · rintro ⟨p,hp,greatest⟩
    refine ⟨p,hp, ?_⟩
    unfold coordinateMax
    apply List.map_congr_left
    intro i hi
    have low := List.mem_range.mp hi
    apply Int.le_antisymm (foldl_max_ge _ _ _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
    apply foldl_max_le _ _ _ (positive p hp i low)
    rintro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    exact greatest q hq i

end Papers.EhrhartCoefficients
