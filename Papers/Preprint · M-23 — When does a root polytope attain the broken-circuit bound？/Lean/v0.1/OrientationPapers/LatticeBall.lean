import OrientationPapers.IntegralRepresentations

namespace Papers.GraphSupportRule

open Circulation CycleReduction FlowRounding

variable {V : Type} [DecidableEq V]

private def oneArc (D : Orientation V) (a : Label D) (b : Label D) : Int :=
  if a = b then 1 else 0

private theorem sum_delta_one {E : Type} [DecidableEq E] (xs : List E) (nd : xs.Nodup)
    (a : E) (w : E → Int) :
    (xs.map fun b => if a = b then w b else 0).sum = if a ∈ xs then w a else 0 := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    by_cases eq : a = b
    · subst a
      simp [ih tail, fresh]
    · simp [ih tail, eq, Ne.symm eq]

private theorem load_one (D : Orientation V) (e : Enumeration (Label D)) (a : Label D) :
    load e (oneArc D a) = 1 := by
  simpa [load, oneArc, e.full] using sum_delta_one e.items e.unique a (fun _ => (1 : Int))

private theorem load_add (e : Enumeration E) (a b : E → Int) :
    load e (fun j => a j + b j) = load e a + load e b := by
  unfold load
  induction e.items with
  | nil => simp
  | cons j xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem load_sub (e : Enumeration E) (a b : E → Int) :
    load e (fun j => a j - b j) = load e a - load e b := by
  unfold load
  induction e.items with
  | nil => simp
  | cons j xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem load_ge_entry (e : Enumeration E) (w : E → Int) (nw : Nonnegative w) (j : E) :
    w j ≤ load e w := by
  have aux (L : List E) (mem : j ∈ L) : w j ≤ (L.map w).sum := by
    induction L with
    | nil => simp at mem
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | h
      · have nonneg : 0 ≤ (L.map w).sum := by
          clear ih
          induction L with
          | nil => simp
          | cons a L it => simp only [List.map_cons, List.sum_cons]; omega
        omega
      · have lower := ih h
        have ha := nw a
        omega
  exact aux e.items (e.full j)

theorem net_oneArc (D : Orientation V) (a : Label D) :
    (net D).eval (oneArc D a) = incidence a.val := by
  funext v
  have point (b : Arc V) (hb : b ∈ D.arcs) :
      extend D (oneArc D a) b * incidence b v =
        if a.val = b then incidence b v else 0 := by
    by_cases eq : a.val = b
    · subst b
      simp [oneArc]
    · have no : a ≠ (⟨b, hb⟩ : Label D) := fun h => eq (congrArg Subtype.val h)
      simp [extend, hb, oneArc, no, eq]
  change ((D.arcs.map fun b => extend D (oneArc D a) b * incidence b v).sum) = _
  rw [List.map_congr_left point]
  simpa [a.property] using sum_delta_one D.arcs D.unique a.val (fun b => incidence b v)

def integralBall (D : Orientation V) (e : Enumeration (Label D)) (n : Nat) (v : V → Int) : Prop :=
  ∃ w, Nonnegative w ∧ (net D).eval w = v ∧ load e w ≤ n

theorem integralBall_zero (D : Orientation V) (e : Enumeration (Label D)) (v : V → Int) :
    integralBall D e 0 v ↔ v = fun _ => 0 := by
  constructor
  · rintro ⟨w, nw, rfl, cost⟩
    have eq : w = fun _ => 0 := by
      funext a
      have lo := nw a
      have hi := load_ge_entry e w nw a
      omega
    rw [eq, (net D).zero]
  · rintro rfl
    exact ⟨fun _ => 0, fun _ => by omega, (net D).zero, by simp [load]⟩

/-- The next ball is the old ball together with its translates by
the arc incidence vectors, including for orientations with cycles. -/
theorem integralBall_successor (D : Orientation V) (e : Enumeration (Label D)) (n : Nat) (v : V → Int) :
    integralBall D e (n+1) v ↔ integralBall D e n v ∨
      ∃ u a : _, integralBall D e n u ∧ v = fun j => u j + incidence (a : Label D).val j := by
  constructor
  · rintro ⟨w, nw, eq, cost⟩
    by_cases small : load e w ≤ n
    · exact Or.inl ⟨w, nw, eq, small⟩
    · have pos : ∃ a, 0 < w a := by
        by_contra no
        have zero : w = fun _ => 0 := by
          funext a
          have lo := nw a
          have hi : ¬ 0 < w a := fun h => no ⟨a,h⟩
          omega
        exact small (by simp [zero, load])
      obtain ⟨a, ha⟩ := pos
      let u := fun j => w j - oneArc D a j
      have un : Nonnegative u := by
        intro j
        by_cases eq : a = j
        · subst j; simp only [u, oneArc, if_true]; omega
        · simpa [u, oneArc, eq] using nw j
      have le : load e u ≤ n := by
        dsimp [u]
        rw [load_sub, load_one]
        omega
      have add : w = fun j => u j + oneArc D a j := by funext j; dsimp [u]; omega
      refine Or.inr ⟨(net D).eval u, a, ⟨u, un, rfl, le⟩, ?_⟩
      have sum := (net D).add u (oneArc D a)
      rw [net_oneArc, ← add, eq] at sum
      exact sum
  · rintro (⟨w, nw, eq, le⟩ | ⟨u, a, ⟨w, nw, eq, le⟩, rfl⟩)
    · exact ⟨w, nw, eq, by omega⟩
    · refine ⟨fun j => w j + oneArc D a j, ?_, ?_, ?_⟩
      · intro j
        have nonneg := nw j
        by_cases h : a = j <;> simp [oneArc, h] <;> omega
      · rw [(net D).add, net_oneArc, eq]
      · rw [load_add, load_one]
        omega

noncomputable def successiveNets (D : Orientation V) (e : Enumeration (Label D)) :
    Nat → List (V → Int)
  | 0 => [fun _ => 0]
  | n+1 => successiveNets D e n ++
    (successiveNets D e n).flatMap (fun u => e.items.map
      (fun a j => u j + incidence a.val j))

theorem successiveNets_mem (D : Orientation V) (e : Enumeration (Label D)) (n : Nat) (v : V → Int) :
    v ∈ successiveNets D e n ↔ integralBall D e n v := by
  induction n generalizing v with
  | zero => simpa [successiveNets] using (integralBall_zero D e v).symm
  | succ n ih =>
    rw [integralBall_successor, successiveNets, List.mem_append, ih v]
    apply or_congr_right
    intro _
    constructor
    · rintro h
      obtain ⟨u, hu, inMap⟩ := List.mem_flatMap.mp h
      obtain ⟨a, _, eq⟩ := List.mem_map.mp inMap
      exact ⟨u, a, (ih u).mp hu, eq.symm⟩
    · rintro ⟨u, a, hu, rfl⟩
      exact List.mem_flatMap.mpr ⟨u, (ih u).mpr hu,
        List.mem_map.mpr ⟨a, e.full a, rfl⟩⟩

theorem successiveNets_lattice (D : Orientation V) (e : Enumeration (Label D)) (n : Nat) (v : V → Int) :
    v ∈ successiveNets D e n ↔ ∃ den : Nat, 0 < den ∧ ∃ w, Nonnegative w ∧
      (net D).eval w = (fun j => (den : Int) * v j) ∧ load e w ≤ (den : Int) * n :=
  (successiveNets_mem D e n v).trans (integral_load_representation D e n v).symm

end Papers.GraphSupportRule
