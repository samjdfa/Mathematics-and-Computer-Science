import OrientationPapers.SignedCirculation
import OrientationPapers.CycleReduction

namespace Papers.GraphSupportRule

open Circulation CycleReduction

variable {V : Type} [DecidableEq V]

structure Orientation (V : Type) where
  arcs : List (Arc V)
  unique : arcs.Nodup
  direction : ∀ e ∈ arcs, reverseArc e ∉ arcs

abbrev Label (D : Orientation V) := {e : Arc V // e ∈ D.arcs}

def extend (D : Orientation V) (w : Label D → Int) (e : Arc V) : Int :=
  if h : e ∈ D.arcs then w ⟨e, h⟩ else 0

@[simp] theorem extend_label (D : Orientation V) (w : Label D → Int) (e : Label D) :
    extend D w e.val = w e := by simp [extend, e.property]

private theorem extend_zero (D : Orientation V) (e : Arc V) :
    extend D (fun _ => 0) e = 0 := by
  unfold extend
  split <;> rfl

private theorem sum_zero_map (xs : List α) : (xs.map (fun _ => (0 : Int))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, Int.zero_add, ih]

def net (D : Orientation V) : AdditiveCoordinates (Label D) V where
  eval w v := (D.arcs.map (fun e => extend D w e * incidence e v)).sum
  zero := by
    funext v
    show (D.arcs.map (fun e => extend D (fun _ => 0) e * incidence e v)).sum = 0
    simp only [extend_zero, Int.zero_mul, sum_zero_map]
  add := by
    intro a b
    funext v
    have combine (e : Arc V) :
        extend D (fun l => a l + b l) e =
          extend D a e + extend D b e := by
      by_cases h : e ∈ D.arcs <;> simp [extend, h]
    simp only [combine, Int.add_mul]
    induction D.arcs with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; omega

def grade (D : Orientation V) (priority : Nat → Option (Label D)) :
    AdditiveCoordinates (Label D) Nat where
  eval w
    | 0 => (D.arcs.map (extend D w)).sum
    | j + 1 => (priority j).elim 0 w
  zero := by
    funext j
    cases j with
    | zero =>
      change (D.arcs.map (fun e => extend D (fun _ => 0) e)).sum = 0
      simp only [extend_zero, sum_zero_map]
    | succ j =>
      change (priority j).elim 0 (fun _ => 0) = 0
      cases priority j <;> rfl
  add := by
    intro a b
    funext j
    cases j with
    | succ j =>
      change (priority j).elim 0 (fun e => a e + b e) =
        (priority j).elim 0 a + (priority j).elim 0 b
      cases priority j <;> rfl
    | zero =>
      have h (e : Arc V) : extend D (fun l => a l + b l) e = extend D a e + extend D b e := by
        by_cases he : e ∈ D.arcs <;> simp [extend, he]
      change (D.arcs.map (extend D (fun l => a l + b l))).sum =
        (D.arcs.map (extend D a)).sum + (D.arcs.map (extend D b)).sum
      induction D.arcs with
      | nil => rfl
      | cons e es ih => simp only [List.map_cons, List.sum_cons, h, ih]; omega

def arcSupport (D : Orientation V) : List (Arc V) :=
  D.arcs ++ D.arcs.map reverseArc

def coefficients (D : Orientation V) (c : List (Arc V)) (e : Label D) : Int :=
  signedMultiplicity c e.val

def Circuit (D : Orientation V) (w : Label D → Int) : Prop :=
  ∃ c, IsCycleIn (arcSupport D) c ∧ w = coefficients D c

private theorem delta_sum {α : Type} [DecidableEq α] {xs : List α}
    (nd : xs.Nodup) (w : α → Int) (a : α) :
    (xs.map (fun x => if x = a then w x else 0)).sum = if a ∈ xs then w a else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no, tail⟩ := List.nodup_cons.mp nd
    by_cases eq : x = a
    · subst x
      simp [ih tail, no]
    · simp [eq, Ne.symm eq, ih tail]

private theorem incidence_reverse (a : Arc V) (v : V) :
    incidence (reverseArc a) v = -incidence a v := by
  unfold incidence reverseArc
  simp only
  omega

private theorem singleton_net (D : Orientation V) (a : Arc V) (v : V) :
    ((net D).eval (coefficients D [a])) v = incidence a v
      ↔ (a ∈ arcSupport D ∨ incidence a v = 0) := by
  have each (x : Arc V) (hx : x ∈ D.arcs) :
      extend D (coefficients D [a]) x * incidence x v =
        ((if x = a then incidence x v else 0) -
          (if x = reverseArc a then incidence x v else 0)) := by
    have reverseEq : (a = reverseArc x) ↔ x = reverseArc a := by
      constructor <;> intro h
      · simpa using (congrArg reverseArc h).symm
      · rw [h, reverseArc_twice]
    have directEq : (a = x) ↔ x = a := eq_comm
    simp only [extend, dif_pos hx, coefficients, signedMultiplicity, List.countP_cons,
      List.countP_nil, Nat.zero_add, beq_iff_eq, directEq, reverseEq]
    by_cases h₁ : x = a <;> by_cases h₂ : x = reverseArc a
    · simp [if_pos h₁, if_pos h₂]
    · simp [if_pos h₁, if_neg h₂]
    · simp [if_neg h₁, if_pos h₂]
    · simp [if_neg h₁, if_neg h₂]
  have sums :
      ((net D).eval (coefficients D [a])) v =
        (if a ∈ D.arcs then incidence a v else 0) -
          (if reverseArc a ∈ D.arcs then incidence (reverseArc a) v else 0) := by
    change (D.arcs.map (fun e => extend D (coefficients D [a]) e * incidence e v)).sum = _
    have aux (xs : List (Arc V)) (sub : ∀ x ∈ xs, x ∈ D.arcs) :
        (xs.map (fun e => extend D (coefficients D [a]) e * incidence e v)).sum =
          (xs.map (fun x => if x = a then incidence x v else 0)).sum -
            (xs.map (fun x => if x = reverseArc a then incidence x v else 0)).sum := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, each x (sub x List.mem_cons_self),
          ih (fun y hy => sub y (List.mem_cons_of_mem _ hy))]
        omega
    have total := aux D.arcs (fun _ h => h)
    rw [delta_sum D.unique (fun x => incidence x v) a,
      delta_sum D.unique (fun x => incidence x v) (reverseArc a)] at total
    by_cases h₁ : a ∈ D.arcs <;> by_cases h₂ : reverseArc a ∈ D.arcs <;>
      simpa only [h₁, h₂, if_true, if_false] using total
  rw [sums, incidence_reverse]
  have support : a ∈ arcSupport D ↔ a ∈ D.arcs ∨ reverseArc a ∈ D.arcs := by
    simp only [arcSupport, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨b, hb, eq⟩)
      · exact Or.inl h
      · have q := congrArg reverseArc eq
        exact Or.inr (by simpa only [reverseArc_twice, ← q] using hb)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨reverseArc a, h, reverseArc_twice a⟩
  rw [support]
  by_cases h₁ : a ∈ D.arcs
  · have h₂ := D.direction a h₁
    simp [h₁, h₂]
  · by_cases h₂ : reverseArc a ∈ D.arcs <;> simp [h₁, h₂, eq_comm]

theorem net_of_arc_list (D : Orientation V) (xs : List (Arc V))
    (support : ∀ e ∈ xs, e ∈ arcSupport D) (v : V) :
    (net D).eval (coefficients D xs) v = divergence xs v := by
  induction xs with
  | nil =>
    change (net D).eval (fun _ => 0) v = 0
    exact congrFun (net D).zero v
  | cons a xs ih =>
    have add : coefficients D (a :: xs) = fun e =>
        coefficients D [a] e + coefficients D xs e :=
      funext fun e => signedMultiplicity_append [a] xs e.val
    rw [add, (net D).add]
    change (net D).eval (coefficients D [a]) v + (net D).eval (coefficients D xs) v =
      divergence ([a] ++ xs) v
    rw [divergence_append, ih (fun e he => support e (List.mem_cons_of_mem _ he))]
    congr 1
    rw [(singleton_net D a v).mpr (Or.inl (support a List.mem_cons_self))]
    by_cases src : a.1 = v <;> by_cases dst : a.2 = v <;>
      simp [divergence, indeg, outdeg, incidence, List.countP_cons, src, dst]

theorem circuit_net_zero (D : Orientation V) {c : Label D → Int} (hc : Circuit D c) :
    (net D).eval c = fun _ => 0 := by
  obtain ⟨xs, ⟨x, p, path, _, _, rfl⟩, rfl⟩ := hc
  funext v
  rw [net_of_arc_list D _ (walk_arcs path)]
  have eq := cycle_balanced path v
  unfold divergence
  rw [eq, Int.sub_self]

theorem circuit_unit (D : Orientation V) {c : Label D → Int} (hc : Circuit D c) :
    UnitVector c := by
  obtain ⟨xs, ⟨x, p, _, _, nd, rfl⟩, rfl⟩ := hc
  have count (xs : List (Arc V)) (h : xs.Nodup) (a : Arc V) : xs.countP (· == a) ≤ 1 := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      obtain ⟨no, tail⟩ := List.nodup_cons.mp h
      by_cases eq : b = a
      · subst b
        have zero : xs.countP (· == a) = 0 := by
          by_cases positive : 0 < xs.countP (· == a)
          · obtain ⟨y, hy, he⟩ := (countP_pos _ _).mp positive
            exact False.elim (no (by simpa using (show y = a by simpa using he) ▸ hy))
          · omega
        simp [List.countP_cons, zero]
      · simpa [List.countP_cons, eq] using ih tail
  intro e
  have h₁ := count (arcList x p) (arcs_nodup nd) e.val
  have h₂ := count (arcList x p) (arcs_nodup nd) (reverseArc e.val)
  simp only [coefficients, signedMultiplicity]
  constructor <;> omega

/-- The manuscript's cycle rule for least integer representations of a
fixed incidence vector, ordered by total weight and then arc priority. -/
theorem least_iff_allowed (D : Orientation V) (priority : Nat → Option (Label D))
    (f : Label D → Int) (nonnegative : Nonnegative f) :
    Least (net D) (grade D priority) f ↔ Allowed (Circuit D) (grade D priority) f := by
  constructor
  · exact least_support_allowed _ _ _ (fun _ => circuit_unit D) (fun _ => circuit_net_zero D) nonnegative
  · apply allowed_support_least
    intro g _ same
    have sameNet (v : V) :
        (D.arcs.map (fun e => extend D f e * incidence e v)).sum =
          (D.arcs.map (fun e => extend D g e * incidence e v)).sum :=
      (congrFun same v).symm
    obtain ⟨cycles, equality, each⟩ := signed_cycles_coefficients D.unique D.direction
      (extend D f) (extend D g) sameNet
    refine ⟨cycles.map (coefficients D), ?_, ?_⟩
    · funext e
      simpa [sumVectors, List.map_map, coefficients, extend_label] using equality e.val e.property
    · intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨x, p, path, nonempty, nd, eq⟩, compat⟩ := each c hc
      refine ⟨⟨c, ⟨x, p, walk_mono path ?_, nonempty, nd, eq⟩, rfl⟩, ?_⟩
      · intro b hb
        obtain ⟨e, he, copied⟩ := List.mem_flatMap.mp hb
        rcases mem_copy_cases copied with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact List.mem_append.mpr (Or.inl he)
        · exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem he))
      · intro e he
        simpa only [extend_label] using compat e.val e.property he

end Papers.GraphSupportRule
