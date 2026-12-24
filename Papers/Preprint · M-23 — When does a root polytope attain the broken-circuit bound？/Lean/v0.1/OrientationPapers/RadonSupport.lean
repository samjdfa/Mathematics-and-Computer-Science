import OrientationPapers.BrokenCircuit

namespace Papers.RadonSupport

variable {E : Type} [DecidableEq E]

/-- The vanishing vectors of a homogeneous column equation. The fixed
signs can be absorbed into the columns before taking this kernel. -/
structure ColumnKernel (E : Type) where
  vanishes : (E → Int) → Prop
  combine : ∀ x y, vanishes x → vanishes y → ∀ a b : Int,
    vanishes (fun i => a * x i - b * y i)

def Supported (s : List E) (x : E → Int) : Prop :=
  ∀ i, i ∉ s → x i = 0

def Nonzero (x : E → Int) : Prop := ∃ i, x i ≠ 0

theorem select_ratio_max (s : List E) (x w : E → Int)
    (positive : ∀ i ∈ s, 0 < x i) (nonempty : s ≠ []) :
    ∃ j ∈ s, ∀ i ∈ s, x j * w i ≤ x i * w j := by
  have transRatio {a b c : E} (hb : 0 < x b)
      (ab : x b * w a ≤ x a * w b)
      (bc : x c * w b ≤ x b * w c)
      (ha : 0 ≤ x a) (hc : 0 ≤ x c) :
      x c * w a ≤ x a * w c := by
    have one := Int.mul_le_mul_of_nonneg_left ab hc
    have two := Int.mul_le_mul_of_nonneg_left bc ha
    have scaled : x b * (x c * w a) ≤ x b * (x a * w c) := by
      calc
        x b * (x c * w a) = x c * (x b * w a) := by ac_rfl
        _ ≤ x c * (x a * w b) := one
        _ = x a * (x c * w b) := by ac_rfl
        _ ≤ x a * (x b * w c) := two
        _ = x b * (x a * w c) := by ac_rfl
    exact Int.le_of_mul_le_mul_left scaled hb
  induction s with
  | nil => exact (nonempty rfl).elim
  | cons a s ih =>
    by_cases empty : s = []
    · subst s
      refine ⟨a, by simp, ?_⟩
      intro i hi
      have eq : i = a := by simpa using hi
      subst i
      exact Int.le_refl _
    · obtain ⟨b, hb, hmax⟩ := ih (fun i hi => positive i (List.mem_cons_of_mem _ hi)) empty
      have pa := positive a List.mem_cons_self
      have pb := positive b (List.mem_cons_of_mem _ hb)
      by_cases h : x b * w a ≤ x a * w b
      · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | rest
        · exact h
        · exact hmax i rest
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | rest
        · exact Int.le_refl _
        · exact transRatio pb (hmax i rest) (by omega)
            (Int.le_of_lt (positive i (List.mem_cons_of_mem _ rest))) (Int.le_of_lt pa)

def PositiveOn (s : List E) (x : E → Int) : Prop :=
  ∀ i ∈ s, 0 < x i

theorem supported_filter {s : List E} {x : E → Int} (h : Supported s x) :
    Supported (s.filter fun i => decide (x i ≠ 0)) x := by
  intro i missing
  by_cases inside : i ∈ s
  · by_cases zero : x i = 0
    · exact zero
    · exact False.elim (missing (List.mem_filter.mpr ⟨inside, decide_eq_true zero⟩))
  · exact h i inside

theorem filter_strict {s : List E} {x : E → Int} {j : E} (atJ : j ∈ s) (zero : x j = 0) :
    (s.filter fun i => decide (x i ≠ 0)).length < s.length := by
  induction s with
  | nil => simp at atJ
  | cons a s ih =>
    by_cases ha : x a ≠ 0
    · have tail : j ∈ s := (List.mem_cons.mp atJ).resolve_left (by
        intro hj; exact ha (hj ▸ zero))
      rw [List.filter_cons_of_pos (p := fun i => decide (x i ≠ 0)) (decide_eq_true ha)]
      exact Nat.succ_lt_succ (ih tail)
    · rw [List.filter_cons_of_neg (p := fun i => decide (x i ≠ 0))
        (fun test => ha (of_decide_eq_true test))]
      exact Nat.lt_succ_of_le (List.length_filter_le (fun i => decide (x i ≠ 0)) s)

/-- In a positive kernel vector's support, eliminate any kernel
direction that is not proportional to it. The extremal cross-ratio
keeps every remaining coefficient nonnegative without division. -/
theorem reduce_support (K : ColumnKernel E) (s : List E) (x w : E → Int)
    (xs : Supported s x) (ws : Supported s w) (xp : PositiveOn s x)
    (hx : K.vanishes x) (hw : K.vanishes w) (ne : s ≠ [])
    (nonparallel : ∀ j ∈ s, ∃ i, x i * w j ≠ x j * w i) :
    ∃ t : List E, t.length < s.length ∧ (∀ i ∈ t, i ∈ s) ∧ t ≠ [] ∧
      ∃ y, Supported t y ∧ PositiveOn t y ∧ K.vanishes y := by
  obtain ⟨j, hj, bound⟩ := select_ratio_max s x w xp ne
  let y : E → Int := fun i => w j * x i - x j * w i
  have ys : Supported s y := by intro i hi; simp [y, xs i hi, ws i hi]
  let t := s.filter fun i => decide (y i ≠ 0)
  have jy : y j = 0 := by simp [y, Int.mul_comm]
  have ty : Supported t y := supported_filter ys
  have tsub : ∀ i ∈ t, i ∈ s := fun i hi => (List.mem_filter.mp hi).1
  have tp : PositiveOn t y := by
    intro i hi
    have nonzero : y i ≠ 0 := by simpa using (List.mem_filter.mp hi).2
    have le := bound i (tsub i hi)
    rw [Int.mul_comm (x i) (w j)] at le
    change 0 < w j * x i - x j * w i
    unfold y at nonzero
    omega
  obtain ⟨i, separated⟩ := nonparallel j hj
  have iy : y i ≠ 0 := by
    intro equals
    apply separated
    change w j * x i - x j * w i = 0 at equals
    rw [Int.mul_comm (w j) (x i)] at equals
    omega
  have tne : t ≠ [] := by
    intro nil
    exact iy (ty i (by simp [nil]))
  exact ⟨t, filter_strict hj jy, tsub, tne, y, ty, tp, K.combine x w hx hw (w j) (x j)⟩

/-- Every nonnegative, nonzero dependence contains a positive
dependence whose support is a circuit. The last conclusion is the
cross-multiplied uniqueness assertion for a circuit relation. -/
theorem positive_circuit (K : ColumnKernel E) (s : List E) (x : E → Int)
    (xs : Supported s x) (xp : PositiveOn s x) (hx : K.vanishes x) (ne : s ≠ []) :
    ∃ t : List E, (∀ i ∈ t, i ∈ s) ∧ t ≠ [] ∧ ∃ y : E → Int,
      Supported t y ∧ PositiveOn t y ∧ K.vanishes y ∧
      (∀ w, Supported t w → K.vanishes w →
        ∃ j ∈ t, ∀ i, y i * w j = y j * w i) := by
  classical
  suffices aux : ∀ n : Nat, ∀ s : List E, s.length = n →
      ∀ x : E → Int, Supported s x → PositiveOn s x → K.vanishes x → s ≠ [] →
      ∃ t : List E, (∀ i ∈ t, i ∈ s) ∧ t ≠ [] ∧ ∃ y : E → Int,
        Supported t y ∧ PositiveOn t y ∧ K.vanishes y ∧
        (∀ w, Supported t w → K.vanishes w →
          ∃ j ∈ t, ∀ i, y i * w j = y j * w i) from aux s.length s rfl x xs xp hx ne
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hn x xs xp hx ne
    by_cases circuit : ∀ w, Supported s w → K.vanishes w →
        ∃ j ∈ s, ∀ i, x i * w j = x j * w i
    · exact ⟨s, fun _ h => h, ne, x, xs, xp, hx, circuit⟩
    · obtain ⟨w, notWitness⟩ := Classical.not_forall.mp circuit
      have ws : Supported s w := by
        by_cases h : Supported s w
        · exact h
        · exact (notWitness (fun a _ => (h a).elim)).elim
      have hw : K.vanishes w := by
        by_cases h : K.vanishes w
        · exact h
        · exact (notWitness (fun _ b => (h b).elim)).elim
      have independent (j : E) (hj : j ∈ s) : ∃ i, x i * w j ≠ x j * w i :=
        Classical.not_forall.mp (fun eq => notWitness (fun _ _ => ⟨j, hj, eq⟩))
      obtain ⟨t, ht, sub, tn, y, ys, yp, hy⟩ := reduce_support K s x w xs ws xp hx hw ne independent
      obtain ⟨u, us, un, z, zs, zp, hz, unique⟩ :=
        ih t.length (hn ▸ ht) t rfl y ys yp hy tn
      exact ⟨u, fun i hi => sub i (us i hi), un, z, zs, zp, hz, unique⟩

/-- A proper support cannot itself carry a nonzero dependence. -/
theorem circuit_minimal {K : ColumnKernel E} {s : List E} {y : E → Int}
    (positive : PositiveOn s y)
    (unique : ∀ w, Supported s w → K.vanishes w →
      ∃ j ∈ s, ∀ i, y i * w j = y j * w i)
    (w : E → Int) (ws : Supported s w) (hw : K.vanishes w)
    {k : E} (hk : k ∈ s) (zero : w k = 0) (i : E) : w i = 0 := by
  obtain ⟨j, hj, eq⟩ := unique w ws hw
  have eqk := eq k
  rw [zero, Int.mul_zero] at eqk
  have zj := (Int.mul_eq_zero.mp eqk).resolve_left (Int.ne_of_gt (positive k hk))
  have eqi := eq i
  rw [zj, Int.mul_zero] at eqi
  exact (Int.mul_eq_zero.mp eqi.symm).resolve_left (Int.ne_of_gt (positive j hj))

end Papers.RadonSupport
