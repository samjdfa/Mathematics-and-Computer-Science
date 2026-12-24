import OrientationPapers.RadonSupport

namespace Papers.RationalLift

/-- A rational bound with denominator known positive. All comparisons
below use cross multiplication, so a common denominator can be
carried through integer linear inequalities. -/
structure Bound where
  num : Int
  den : Int
  positive : 0 < den

def leBound (a b : Bound) : Prop := a.num*b.den ≤ b.num*a.den

theorem leBound_refl (a : Bound) : leBound a a := le_rfl

theorem leBound_total (a b : Bound) : leBound a b ∨ leBound b a :=
  Int.le_total _ _

theorem leBound_trans {a b c : Bound} (ab : leBound a b) (bc : leBound b c) : leBound a c := by
  have left := Int.mul_le_mul_of_nonneg_right ab c.positive.le
  have right := Int.mul_le_mul_of_nonneg_right bc a.positive.le
  have scaled : (a.num*c.den)*b.den ≤ (c.num*a.den)*b.den := by
    exact (by simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using left).trans
      (by simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using right)
  unfold leBound
  by_contra nope
  have bad : c.num*a.den < a.num*c.den := by omega
  have prod := Int.mul_pos (show 0 < a.num*c.den-c.num*a.den by omega) b.positive
  rw [Int.sub_mul] at prod
  omega

private theorem select_max (xs : List Bound) (ne : xs ≠ []) :
    ∃ b ∈ xs, ∀ x ∈ xs, leBound x b := by
  induction xs with
  | nil => exact (ne rfl).elim
  | cons a xs ih =>
    by_cases empty : xs = []
    · subst xs
      refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      have eq : x = a := by simpa using hx
      rw [eq]
      exact leBound_refl _
    · obtain ⟨b, hb, top⟩ := ih empty
      rcases leBound_total a b with ab | ba
      · refine ⟨b, List.mem_cons_of_mem _ hb, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | tail
        · exact ab
        · exact top _ tail
      · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | tail
        · exact leBound_refl _
        · exact leBound_trans (top _ tail) ba

private theorem select_min (xs : List Bound) (ne : xs ≠ []) :
    ∃ b ∈ xs, ∀ x ∈ xs, leBound b x := by
  induction xs with
  | nil => exact (ne rfl).elim
  | cons a xs ih =>
    by_cases empty : xs = []
    · subst xs
      refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      have eq : x = a := by simpa using hx
      rw [eq]
      exact leBound_refl _
    · obtain ⟨b, hb, low⟩ := ih empty
      rcases leBound_total a b with ab | ba
      · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | tail
        · exact leBound_refl _
        · exact leBound_trans ab (low _ tail)
      · refine ⟨b, List.mem_cons_of_mem _ hb, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | tail
        · exact ba
        · exact low _ tail

/-- Exact rational interval lifting, including one-sided and empty
families of bounds. A witness can be chosen at an extremal bound. -/
theorem choose_rational_between (lower upper : List Bound)
    (compatible : ∀ l ∈ lower, ∀ u ∈ upper, leBound l u) :
    ∃ x : Bound, (∀ l ∈ lower, leBound l x) ∧ (∀ u ∈ upper, leBound x u) := by
  by_cases lzero : lower = []
  · subst lower
    by_cases uzero : upper = []
    · subst upper
      exact ⟨⟨0,1,by omega⟩, by simp, by simp⟩
    · obtain ⟨b, _, low⟩ := select_min upper uzero
      exact ⟨b, by simp, low⟩
  · obtain ⟨b, hb, max⟩ := select_max lower lzero
    exact ⟨b, max, fun u hu => compatible b hb u hu⟩

/-- After clearing the other variables, a row constrains the
remaining unknown by a * x ≥ b. -/
structure Row where
  a : Int
  b : Int
  deriving DecidableEq

def Satisfies (rows : List Row) (x : Bound) : Prop :=
  ∀ row ∈ rows, row.b * x.den ≤ row.a * x.num

def EliminationConditions (rows : List Row) : Prop :=
  (∀ row ∈ rows, row.a = 0 → row.b ≤ 0) ∧
  ∀ lower ∈ rows, ∀ upper ∈ rows, 0 < lower.a → upper.a < 0 →
    lower.b * (-upper.a) ≤ (-upper.b) * lower.a

/-- The Fourier–Motzkin elimination step over cleared integer rows:
the pairwise projected inequalities are sufficient to recover a
rational value of the eliminated coordinate. -/
theorem lift_eliminated_coordinate (rows : List Row) (compatible : EliminationConditions rows) :
    ∃ x : Bound, Satisfies rows x := by
  let lows := (rows.filter fun row => decide (0 < row.a)).attach |>.map (fun w =>
    let hp : 0 < w.val.a := by simpa using (List.mem_filter.mp w.property).2
    ⟨w.val.b, w.val.a, hp⟩ : Bound)
  let highs := (rows.filter fun row => decide (row.a < 0)).attach |>.map (fun w =>
    let hp : w.val.a < 0 := by simpa using (List.mem_filter.mp w.property).2
    ⟨-w.val.b, -w.val.a, by omega⟩ : Bound)
  have fit (l : Bound) (hl : l ∈ lows) (u : Bound) (hu : u ∈ highs) : leBound l u := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
    have aa := List.mem_filter.mp a.property
    have bb := List.mem_filter.mp b.property
    exact compatible.2 a.val aa.1 b.val bb.1 (by simpa using aa.2) (by simpa using bb.2)
  obtain ⟨x, below, above⟩ := choose_rational_between lows highs fit
  refine ⟨x, fun row hr => ?_⟩
  by_cases hpos : 0 < row.a
  · have present : row ∈ rows.filter (fun row => decide (0 < row.a)) :=
      List.mem_filter.mpr ⟨hr, by simp [hpos]⟩
    let p : {a // a ∈ rows.filter (fun row => decide (0 < row.a))} := ⟨row,present⟩
    have l : (⟨row.b,row.a,hpos⟩ : Bound) ∈ lows :=
      List.mem_map.mpr ⟨p, by simp [p], rfl⟩
    have ans := below _ l
    exact (show row.b*x.den ≤ x.num*row.a from ans).trans_eq (Int.mul_comm _ _)
  · by_cases hneg : row.a < 0
    · have present : row ∈ rows.filter (fun row => decide (row.a < 0)) :=
        List.mem_filter.mpr ⟨hr, by simp [hneg]⟩
      let p : {a // a ∈ rows.filter (fun row => decide (row.a < 0))} := ⟨row,present⟩
      have u : (⟨-row.b,-row.a,by omega⟩ : Bound) ∈ highs :=
        List.mem_map.mpr ⟨p, by simp [p], rfl⟩
      have ans := above _ u
      change x.num*(-row.a) ≤ (-row.b)*x.den at ans
      rw [Int.mul_neg, Int.neg_mul, Int.mul_comm x.num row.a] at ans
      omega
    · have zero : row.a = 0 := by omega
      have b := compatible.1 row hr zero
      simpa [zero] using Int.mul_le_mul_of_nonneg_right b x.positive.le

end Papers.RationalLift
