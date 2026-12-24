import OrientationPapers.RadonSupport
import Batteries.Tactic.Init

namespace Papers.RadonSupport

variable {E : Type} [DecidableEq E]

def evaluation (labels : List E) (C : E → Nat → Int) (w : E → Int) (j : Nat) : Int :=
  (labels.map fun i => w i * C i j).sum

theorem evaluation_combine (labels : List E) (C : E → Nat → Int)
    (x y : E → Int) (a b : Int) (j : Nat) :
    evaluation labels C (fun i => a * x i - b * y i) j =
      a * evaluation labels C x j - b * evaluation labels C y j := by
  induction labels with
  | nil => simp [evaluation]
  | cons i rest ih =>
    simp only [evaluation, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]
    omega

def columnKernel (labels : List E) (C : E → Nat → Int) : ColumnKernel E where
  vanishes := fun x => ∀ j, evaluation labels C x j = 0
  combine := fun x y hx hy a b j => by rw [evaluation_combine, hx, hy]; simp

def positivePart (x : E → Int) (i : E) : Int := max (x i) 0

theorem difference_parts (x : E → Int) :
    (fun i => 1 * positivePart x i - 1 * positivePart (fun i => -x i) i) = x := by
  funext i
  simp only [positivePart, Int.one_mul]
  omega

def delta (i : E) (d : Int) (j : E) : Int := if j = i then d else 0

theorem evaluation_single (labels : List E) (unique : labels.Nodup)
    (C : E → Nat → Int) (i : E) (present : i ∈ labels) (d : Int) (j : Nat) :
    evaluation labels C (delta i d) j = d * C i j := by
  induction labels with
  | nil => simp at present
  | cons a rest ih =>
    obtain ⟨notIn, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp present with eq | inside
    · subst a
      have zeroOutside (xs : List E) : i ∉ xs → evaluation xs C (delta i d) j = 0 := by
        induction xs with
        | nil => intro _; rfl
        | cons k ks step =>
          intro outside
          have ne : k ≠ i := by
            intro eq
            subst k
            exact outside List.mem_cons_self
          have nr : i ∉ ks := fun h => outside (List.mem_cons_of_mem _ h)
          change delta i d k * C k j + evaluation ks C (delta i d) j = 0
          rw [step nr]
          simp [delta, ne]
      have zero := zeroOutside rest notIn
      change delta i d i * C i j + evaluation rest C (delta i d) j = _
      simp [delta, zero]
    · have ne : a ≠ i := by intro eq; subst a; exact notIn inside
      change delta i d a * C a j + evaluation rest C (delta i d) j = _
      simp [delta, ne, ih tail inside]

def Independent (labels : List E) (C : E → Nat → Int) (s : List E) : Prop :=
  ∀ w, Supported s w → (∀ j, evaluation labels C w j = 0) → ∀ i, w i = 0

/-- The section uses the zeroth coordinate 1. Emptiness means that
a configuration point represented by a nonnegative combination of
the simplex columns must already be one of its vertex labels. -/
def EmptySimplex (labels : List E) (C : E → Nat → Int) (s : List E) : Prop :=
  ∀ i ∈ labels, ∀ w, Supported s w → (∀ k, 0 ≤ w k) → ∀ d : Int, 0 < d →
    (∀ j, evaluation labels C w j = d * C i j) → i ∈ s

def StrictCircuit (labels : List E) (C : E → Nat → Int) (t : List E) (w : E → Int) : Prop :=
  t ≠ [] ∧ Supported t w ∧ (∀ i ∈ t, w i ≠ 0) ∧
    (∀ j, evaluation labels C w j = 0) ∧
    (∀ x, Supported t x → (∀ j, evaluation labels C x j = 0) →
      ∀ i ∈ t, x i = 0 → ∀ j, x j = 0)

def RadonClosed (labels : List E) (C : E → Nat → Int) : Prop :=
  ∀ t w, (∀ i ∈ t, i ∈ labels) → StrictCircuit labels C t w →
    ∃ i ∈ labels, ∃ d : Int, 0 < d ∧
      ∀ j, evaluation labels C (positivePart w) j = d * C i j

private def align (sign : E → Bool) (x : E → Int) : E → Int :=
  fun i => if sign i then -x i else x i

private theorem align_twice (sign : E → Bool) (x : E → Int) :
    align sign (align sign x) = x := by
  funext i
  cases h : sign i <;> simp [align, h]

private theorem align_combine (sign : E → Bool) (x y : E → Int) (a b : Int) :
    align sign (fun i => a * x i - b * y i) =
      fun i => a * align sign x i - b * align sign y i := by
  funext i
  cases h : sign i <;> simp [align, h, Int.mul_neg, Int.neg_sub] <;> omega

private def alignedKernel (labels : List E) (C : E → Nat → Int) (sign : E → Bool) : ColumnKernel E where
  vanishes := fun w => ∀ j, evaluation labels C (align sign w) j = 0
  combine := fun x y hx hy a b j => by rw [align_combine, evaluation_combine, hx, hy]; simp

/-- The circuit support has the same signs as the original dependence
and vanishes on every label where the original dependence vanished. -/
theorem conformal_circuit (labels : List E) (C : E → Nat → Int) (x : E → Int)
    (support : Supported labels x) (nonzero : Nonzero x)
    (equation : ∀ j, evaluation labels C x j = 0) :
    ∃ t w, (∀ i ∈ t, i ∈ labels) ∧ StrictCircuit labels C t w ∧
      (∀ i, 0 < w i → 0 < x i) ∧ (∀ i, w i < 0 → x i < 0) := by
  let sign := fun i => decide (x i < 0)
  let s := labels.filter fun i => decide (x i ≠ 0)
  have sub (i : E) (hi : i ∈ s) : i ∈ labels := (List.mem_filter.mp hi).1
  have xs : Supported s (align sign x) := by
    intro i hi
    have eq := supported_filter support i hi
    simp [align, eq]
  have xp : PositiveOn s (align sign x) := by
    intro i hi
    have nz : x i ≠ 0 := by simpa using (List.mem_filter.mp hi).2
    by_cases negative : x i < 0
    · simp [align, sign, negative]
    · have pos : 0 < x i := by omega
      simpa [align, sign, negative] using pos
  have sn : s ≠ [] := by
    obtain ⟨i, hi⟩ := nonzero
    intro empty
    have orig : i ∈ labels := by
      by_cases h : i ∈ labels
      · exact h
      · exact (hi (support i h)).elim
    have mem : i ∈ s := List.mem_filter.mpr ⟨orig, by simp [hi]⟩
    simpa [empty] using mem
  let K := alignedKernel labels C sign
  have kx : K.vanishes (align sign x) := by
    change ∀ j, evaluation labels C (align sign (align sign x)) j = 0
    rw [align_twice]
    exact equation
  obtain ⟨t, ts, nt, y, ys, yp, hy, unique⟩ := positive_circuit K s _ xs xp kx sn
  let w := align sign y
  have ws : Supported t w := by intro i hi; simp [w, align, ys i hi]
  have wy (i : E) (hi : i ∈ t) : w i ≠ 0 := by
    have pos := yp i hi
    by_cases minus : x i < 0 <;> simp [w, align, sign, minus, Int.ne_of_gt pos]
  have minimal (v : E → Int) (vs : Supported t v)
      (hv : ∀ j, evaluation labels C v j = 0) (i : E) (hi : i ∈ t) (zero : v i = 0)
      (j : E) : v j = 0 := by
    have zs : Supported t (align sign v) := by intro k hk; simp [align, vs k hk]
    have hz : K.vanishes (align sign v) := by
      change ∀ j, evaluation labels C (align sign (align sign v)) j = 0
      rw [align_twice]
      exact hv
    have gone := circuit_minimal yp unique (align sign v) zs hz hi (by simp [align, zero]) j
    by_cases minus : x j < 0 <;> simpa [align, sign, minus] using gone
  refine ⟨t, w, fun i hi => sub i (ts i hi), ⟨nt, ws, wy, hy, minimal⟩, ?_, ?_⟩
  · intro i hi
    have mem : i ∈ t := by
      by_cases h : i ∈ t
      · exact h
      · exact (Int.ne_of_gt hi (ws i h)).elim
    have pos := yp i mem
    have nx := xp i (ts i mem)
    by_cases minus : x i < 0
    · simp [w, align, sign, minus] at hi
      omega
    · simpa [align, sign, minus] using nx
  · intro i hi
    have mem : i ∈ t := by
      by_cases h : i ∈ t
      · exact h
      · exact (Int.ne_of_lt hi (ws i h)).elim
    have pos := yp i mem
    by_cases minus : x i < 0
    · exact minus
    · simp [w, align, sign, minus] at hi
      omega

/-- Proper intersection of empty simplices in the rational section.
The input witnesses use a common denominator. Equality of the
coefficient functions puts the point in the common face. -/
theorem empty_intersection (labels : List E) (C : E → Nat → Int)
    (distinct : labels.Nodup) (closed : RadonClosed labels C) (S T : List E)
    (subS : ∀ i ∈ S, i ∈ labels) (subT : ∀ i ∈ T, i ∈ labels)
    (indS : Independent labels C S) (indT : Independent labels C T)
    (emptyS : EmptySimplex labels C S) (emptyT : EmptySimplex labels C T)
    (a b : E → Int) (aS : Supported S a) (bT : Supported T b)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    (same : ∀ j, evaluation labels C a j = evaluation labels C b j) :
    a = b := by
  classical
  by_contra different
  let x := fun i => a i - b i
  have xs : Supported labels x := by
    intro i hi
    simp [x, aS i (fun h => hi (subS i h)), bT i (fun h => hi (subT i h))]
  have nz : Nonzero x := by
    by_contra zero
    apply different
    funext i
    by_contra ne
    exact zero ⟨i, by unfold x; omega⟩
  have vanishes (j : Nat) : evaluation labels C x j = 0 := by
    have eq := evaluation_combine labels C a b 1 1 j
    simpa [x, same] using eq
  obtain ⟨t, w, sub, circuit, plus, minus⟩ := conformal_circuit labels C x xs nz vanishes
  obtain ⟨i, il, d, dp, point⟩ := closed t w sub circuit
  let p := positivePart w
  let q := positivePart (fun i => -w i)
  have pS : Supported S p := by
    intro k hk
    have sign : w k ≤ 0 := by
      by_contra h
      have positive : 0 < w k := by omega
      have zero := aS k hk
      have nonnegative := bn k
      have difference := plus k positive
      change 0 < a k - b k at difference
      omega
    change max (w k) 0 = 0
    exact Int.max_eq_right sign
  have qT : Supported T q := by
    intro k hk
    have sign : 0 ≤ w k := by
      by_contra h
      have negative : w k < 0 := by omega
      have zero := bT k hk
      have nonnegative := an k
      have difference := minus k negative
      change a k - b k < 0 at difference
      omega
    change max (-w k) 0 = 0
    exact Int.max_eq_right (by omega)
  have sameParts (j : Nat) : evaluation labels C p j = evaluation labels C q j := by
    have eq := evaluation_combine labels C p q 1 1 j
    change evaluation labels C (fun i => 1 * positivePart w i -
      1 * positivePart (fun i => -w i) i) j = _ at eq
    rw [difference_parts, circuit.2.2.2.1] at eq
    omega
  have iS := emptyS i il p pS (fun k => Int.le_max_right _ _) d dp point
  have iT := emptyT i il q qT (fun k => Int.le_max_right _ _) d dp
    (fun j => (sameParts j).symm.trans (point j))
  have uniqueWeight (s : List E) (ind : Independent labels C s) (iv : i ∈ s)
      (v : E → Int) (vs : Supported s v)
      (eq : ∀ j, evaluation labels C v j = d * C i j) : v i = d := by
    let u := fun k => v k - delta i d k
    have us : Supported s u := by
      intro k hk
      have ne : k ≠ i := fun e => hk (e ▸ iv)
      simp [u, vs k hk, delta, ne]
    have hu (j : Nat) : evaluation labels C u j = 0 := by
      have h := evaluation_combine labels C v (delta i d) 1 1 j
      simpa [u, eq, evaluation_single labels distinct C i il] using h
    have h := ind u us hu i
    simp [u, delta] at h
    omega
  have excess := uniqueWeight S indS iS p pS point
  have deficit := uniqueWeight T indT iT q qT (fun j => (sameParts j).symm.trans (point j))
  change max (w i) 0 = d at excess
  change max (-w i) 0 = d at deficit
  by_cases sign : 0 ≤ w i
  · rw [Int.max_eq_right (show -w i ≤ 0 by omega)] at deficit
    omega
  · rw [Int.max_eq_right (show w i ≤ 0 by omega)] at excess
    omega

end Papers.RadonSupport
