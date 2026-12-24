import OrientationPapers.Positions

namespace Papers.MultiplicityCount

/-- All ordered weak compositions of n into k coordinates. -/
def allocations (n : Nat) : Nat → List (List Nat)
  | 0 => if n = 0 then [[]] else []
  | k + 1 => (List.range (n + 1)).flatMap fun i =>
      (allocations (n - i) k).map (List.cons i)

theorem mem_allocations (n k : Nat) (xs : List Nat) :
    xs ∈ allocations n k ↔ xs.length = k ∧ xs.sum = n := by
  induction k generalizing n xs with
  | zero =>
    cases xs <;> by_cases eq : n = 0 <;> simp [allocations, eq, eq_comm]
  | succ k ih =>
    cases xs with
    | nil =>
      constructor
      · intro mem
        obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp mem
        obtain ⟨ys, _, eq⟩ := List.mem_map.mp hi
        cases eq
      · simp
    | cons a as =>
      constructor
      · intro mem
        obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp mem
        obtain ⟨ys, hys, eq⟩ := List.mem_map.mp hm
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        obtain ⟨len, total⟩ := (ih (n - i) ys).mp hys
        have le := List.mem_range.mp hi
        constructor
        · simp [len]
        · simp only [List.sum_cons]
          omega
      · rintro ⟨len, total⟩
        have hlen : as.length = k := by simp at len; omega
        have ht : as.sum = n - a := by simp only [List.sum_cons] at total; omega
        have bound : a < n + 1 := by simp only [List.sum_cons] at total; omega
        exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr bound,
          List.mem_map.mpr ⟨as, (ih _ _).mpr ⟨hlen, ht⟩, rfl⟩⟩

theorem allocations_nodup (n k : Nat) : (allocations n k).Nodup := by
  induction k generalizing n with
  | zero => by_cases h : n = 0 <;> simp [allocations, h]
  | succ k ih =>
    apply Papers.Layers.flat_unique
    · exact List.nodup_range
    · intro i
      exact Papers.Layers.map_unique _ _ (ih (n - i))
        (fun x _ y _ eq => (List.cons.inj eq).2)
    · intro i j p hi hj
      obtain ⟨xs, _, eq₁⟩ := List.mem_map.mp hi
      obtain ⟨ys, _, eq₂⟩ := List.mem_map.mp hj
      exact (List.cons.inj (eq₁.trans eq₂.symm)).1

/-- A least representation with s used arcs has s strictly positive
multiplicities and a nonnegative unused budget. Subtracting one from
each used arc gives exactly one weak composition of j-s into s+1
coordinates. -/
theorem support_multiplicity_bijection (j s : Nat) (bound : s ≤ j) :
    (∀ xs ∈ allocations (j - s) (s + 1),
      ∃ slack multiplicities, xs = slack :: multiplicities.map (· - 1) ∧
        multiplicities.length = s ∧ (∀ m ∈ multiplicities, 0 < m) ∧
        slack + multiplicities.sum = j) ∧
    (∀ (slack : Nat) (multiplicities : List Nat),
      multiplicities.length = s → (∀ m ∈ multiplicities, 0 < m) →
      slack + multiplicities.sum = j →
      slack :: multiplicities.map (· - 1) ∈ allocations (j - s) (s + 1)) := by
  have sumUp (xs : List Nat) : (xs.map (· + 1)).sum = xs.sum + xs.length := by
    induction xs with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have sumDown (xs : List Nat) (pos : ∀ m ∈ xs, 0 < m) :
      (xs.map (· - 1)).sum + xs.length = xs.sum := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      have pa := pos a List.mem_cons_self
      have eq := ih (fun m hm => pos m (List.mem_cons_of_mem _ hm))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  constructor
  · intro xs hx
    obtain ⟨length, sum⟩ := (mem_allocations _ _ _).mp hx
    cases xs with
    | nil => simp at length
    | cons a as =>
      refine ⟨a, as.map (· + 1), ?_, ?_, ?_, ?_⟩
      · simp [List.map_map, Function.comp_def]
      · simp only [List.length_cons] at length
        simp only [List.length_map]
        omega
      · intro m mem
        obtain ⟨x, _, eq⟩ := List.mem_map.mp mem
        omega
      · rw [sumUp]
        simp only [List.length_cons, List.sum_cons] at length sum
        omega
  · intro slack xs len pos sum
    apply (mem_allocations _ _ _).mpr
    constructor
    · simp [len]
    · have eq := sumDown xs pos
      simp only [List.sum_cons]
      omega

end Papers.MultiplicityCount
