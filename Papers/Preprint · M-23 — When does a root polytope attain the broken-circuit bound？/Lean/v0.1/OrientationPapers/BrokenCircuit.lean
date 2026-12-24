import Std
import Std.Internal.Rat

/-! The span-preserving involution in the proof of (eq:nbc). -/
namespace Papers.BrokenCircuit

open Std.Internal

abbrev Mask (n : Nat) := Fin n → Bool
abbrev Vector (d : Nat) := Fin d → Rat

/-- Rational span of the selected columns, expressed by its closure rules. -/
inductive Span {n d : Nat} (b : Fin n → Vector d) (s : Mask n) : Vector d → Prop
  | column : ∀ i, s i = true → Span b s (b i)
  | zero : Span b s (fun _ => 0)
  | add : Span b s x → Span b s y → Span b s (fun j => x j + y j)
  | scale : ∀ c : Rat, Span b s x → Span b s (fun j => c * x j)

theorem span_substitute {n d : Nat} {b : Fin n → Vector d} {s t : Mask n}
    (h : ∀ i, s i = true → Span b t (b i)) {x : Vector d} :
    Span b s x → Span b t x := by
  intro hx
  induction hx with
  | column i hi => exact h i hi
  | zero => exact .zero
  | add _ _ u v => exact .add u v
  | scale c _ u => exact .scale c u

def above (s : Mask n) (i : Fin n) : Mask n :=
  fun j => s j && decide (i < j)

def toggle (s : Mask n) (i : Fin n) : Mask n :=
  fun j => if j = i then !s j else s j

def Eligible (b : Fin n → Vector d) (s : Mask n) (i : Fin n) : Prop :=
  Span b (above s i) (b i)

def IsPivot (b : Fin n → Vector d) (s : Mask n) (i : Fin n) : Prop :=
  Eligible b s i ∧ ∀ j, i < j → ¬ Eligible b s j

theorem pivot_unique {b : Fin n → Vector d} {s : Mask n} {i j : Fin n}
    (hi : IsPivot b s i) (hj : IsPivot b s j) : i = j := by
  by_cases h : i = j
  · exact h
  exfalso
  have cmp : i < j ∨ j < i := by omega
  exact cmp.elim (fun lt => hi.2 j lt hj.1) (fun lt => hj.2 i lt hi.1)

theorem above_toggle {s : Mask n} {i j : Fin n} (h : i ≤ j) :
    above (toggle s i) j = above s j := by
  funext k
  by_cases eq : k = i
  · subst k
    have notLt : ¬ j < i := by omega
    simp [above, notLt]
  · simp [above, toggle, eq]

theorem pivot_toggle {b : Fin n → Vector d} {s : Mask n} {i : Fin n}
    (h : IsPivot b s i) : IsPivot b (toggle s i) i := by
  refine ⟨?_, ?_⟩
  · unfold Eligible at *
    rw [above_toggle (i := i) (j := i) (by omega)]
    exact h.1
  · intro j hij
    unfold Eligible
    rw [above_toggle (by omega : i ≤ j)]
    exact h.2 j hij

theorem toggle_twice (s : Mask n) (i : Fin n) : toggle (toggle s i) i = s := by
  funext j
  by_cases eq : j = i <;> simp [toggle, eq]

theorem toggle_ne (s : Mask n) (i : Fin n) : toggle s i ≠ s := by
  intro eq
  have h := congrFun eq i
  cases v : s i <;> simp [toggle, v] at h

theorem span_toggle_forward {b : Fin n → Vector d} {s : Mask n} {i : Fin n}
    (h : Eligible b s i) {x : Vector d} :
    Span b s x → Span b (toggle s i) x := by
  apply span_substitute
  intro j hj
  by_cases eq : j = i
  · subst j
    apply span_substitute _ h
    intro k hk
    have hk' : s k = true ∧ i < k := by simpa [above] using hk
    have hne : k ≠ i := by omega
    exact .column k (by simpa [toggle, hne] using hk'.1)
  · exact .column j (by simpa [toggle, eq] using hj)

theorem span_toggle_iff {b : Fin n → Vector d} {s : Mask n} {i : Fin n}
    (h : Eligible b s i) (x : Vector d) :
    Span b (toggle s i) x ↔ Span b s x := by
  refine ⟨?_, span_toggle_forward h⟩
  have h' : Eligible b (toggle s i) i := by
    unfold Eligible at *
    simpa only [above_toggle (i := i) (j := i) (by omega)] using h
  intro hx
  simpa only [toggle_twice] using span_toggle_forward h' hx

noncomputable def cancel (b : Fin n → Vector d) (s : Mask n) : Mask n := by
  classical
  exact if h : ∃ i, IsPivot b s i then toggle s (Classical.choose h) else s

theorem cancel_eq_toggle {b : Fin n → Vector d} {s : Mask n} {i : Fin n}
    (hi : IsPivot b s i) : cancel b s = toggle s i := by
  classical
  have h : ∃ j, IsPivot b s j := ⟨i, hi⟩
  unfold cancel
  rw [dif_pos h, pivot_unique (Classical.choose_spec h) hi]

theorem cancel_twice (b : Fin n → Vector d) (s : Mask n) :
    cancel b (cancel b s) = s := by
  classical
  by_cases h : ∃ i, IsPivot b s i
  · obtain ⟨i, hi⟩ := h
    rw [cancel_eq_toggle hi, cancel_eq_toggle (pivot_toggle hi), toggle_twice]
  · have hs : cancel b s = s := by simp [cancel, h]
    rw [hs, hs]

theorem cancel_preserves_span (b : Fin n → Vector d) (s : Mask n) (x : Vector d) :
    Span b (cancel b s) x ↔ Span b s x := by
  classical
  by_cases h : ∃ i, IsPivot b s i
  · obtain ⟨i, hi⟩ := h
    rw [cancel_eq_toggle hi, span_toggle_iff hi.1]
  · simp [cancel, h]

theorem eligible_has_pivot {b : Fin n → Vector d} {s : Mask n}
    (h : ∃ i, Eligible b s i) : ∃ i, IsPivot b s i := by
  suffices grow : ∀ k : Nat, ∀ i : Fin n, n - i.val ≤ k →
      Eligible b s i → ∃ j, IsPivot b s j by
    obtain ⟨i, hi⟩ := h
    exact grow n i (by omega) hi
  intro k
  induction k with
  | zero =>
    intro i hi _
    have := i.isLt
    omega
  | succ k ih =>
    intro i hi eligible
    by_cases pivot : IsPivot b s i
    · exact ⟨i, pivot⟩
    · classical
      have later : ∃ j, i < j ∧ Eligible b s j := by
        apply Classical.byContradiction
        intro hx
        exact pivot ⟨eligible, fun j hij hj => hx ⟨j, hij, hj⟩⟩
      obtain ⟨j, hij, hj⟩ := later
      exact ih j (by omega) hj

theorem cancel_fixed_iff (b : Fin n → Vector d) (s : Mask n) :
    cancel b s = s ↔ ∀ i, ¬ Eligible b s i := by
  constructor
  · intro eq i hi
    obtain ⟨j, hj⟩ := eligible_has_pivot ⟨i, hi⟩
    rw [cancel_eq_toggle hj] at eq
    exact toggle_ne s j eq
  · intro h
    classical
    have noPivot : ¬ ∃ i, IsPivot b s i := fun ⟨i, hi⟩ => h i hi.1
    simp [cancel, noPivot]

/-- The factor `(-1)^|J|` on a list of distinct labels. -/
def sign (s : Mask n) : List (Fin n) → Int
  | [] => 1
  | j :: js => if s j then -sign s js else sign s js

theorem sign_toggle (s : Mask n) (i : Fin n) (labels : List (Fin n))
    (distinct : labels.Nodup) :
    sign (toggle s i) labels = if i ∈ labels then -sign s labels else sign s labels := by
  induction labels with
  | nil => simp [sign]
  | cons j js ih =>
    obtain ⟨notMem, distinctTail⟩ := List.nodup_cons.mp distinct
    by_cases eq : j = i
    · subst j
      cases h : s i <;> simp [sign, toggle, notMem, h, ih distinctTail]
    · cases h : s j <;> by_cases mem : i ∈ js <;>
        simp [sign, toggle, eq, Ne.symm eq, h, mem, ih distinctTail]

theorem cancel_reverses_sign {b : Fin n → Vector d} {s : Mask n} {i : Fin n}
    (hi : IsPivot b s i) (labels : List (Fin n)) (distinct : labels.Nodup)
    (mem : i ∈ labels) : sign (cancel b s) labels = -sign s labels := by
  rw [cancel_eq_toggle hi, sign_toggle s i labels distinct, if_pos mem]

end Papers.BrokenCircuit
