import OrientationPapers.GraphBase

namespace Papers.Circulation

abbrev Arc (V : Type) := V × V

def indeg [DecidableEq V] (edges : List (Arc V)) (v : V) :=
  edges.countP (fun e => e.2 == v)

def outdeg [DecidableEq V] (edges : List (Arc V)) (v : V) :=
  edges.countP (fun e => e.1 == v)

def Balanced [DecidableEq V] (edges : List (Arc V)) : Prop :=
  ∀ v, indeg edges v = outdeg edges v

inductive Walk (edges : List (Arc V)) : V → List V → V → Prop
  | nil (v) : Walk edges v [] v
  | cons {x y z : V} {rest : List V} : (x,y) ∈ edges → Walk edges y rest z →
      Walk edges x (y :: rest) z

theorem countP_pos {α : Type} (p : α → Bool) (xs : List α) :
    0 < xs.countP p ↔ ∃ a ∈ xs, p a = true := List.countP_pos_iff

/-- Arrival along a used arc permits a next used arc in an integral
circulation. -/
theorem continue_walk [DecidableEq V] {edges : List (Arc V)} (h : Balanced edges)
    {u v : V} (incoming : (u,v) ∈ edges) : ∃ w, (v,w) ∈ edges := by
  have pos : 0 < indeg edges v := (countP_pos _ _).mpr ⟨(u,v), incoming, by simp⟩
  rw [h v] at pos
  obtain ⟨⟨a,b⟩, mem, eq⟩ := (countP_pos _ _).mp pos
  have same : a = v := by simpa using eq
  subst a
  exact ⟨b, mem⟩

theorem prefix_of_mem {edges : List (Arc V)} {x y u : V} {route : List V}
    (h : Walk edges x route y) (mem : u ∈ x :: route) :
    ∃ p, Walk edges x p u ∧ p.length ≤ route.length := by
  induction h with
  | nil x =>
    have eq : u = x := by simpa using mem
    subst u
    exact ⟨[], .nil _, Nat.le_refl _⟩
  | @cons x v y rest he _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst u
      exact ⟨[], .nil _, Nat.zero_le _⟩
    · obtain ⟨p, hp, hlen⟩ := ih tail
      exact ⟨v :: p, .cons he hp, Nat.succ_le_succ hlen⟩

theorem walk_length_from_incoming [DecidableEq V] {edges : List (Arc V)}
    (balance : Balanced edges) {u v : V} (incoming : (u,v) ∈ edges) (n : Nat) :
    ∃ p w, Walk edges v p w ∧ p.length = n ∧ ∃ a, (a,w) ∈ edges := by
  induction n generalizing u v with
  | zero => exact ⟨[], v, .nil _, rfl, u, incoming⟩
  | succ n ih =>
    obtain ⟨next, he⟩ := continue_walk balance incoming
    obtain ⟨p, w, hp, len, last⟩ := ih he
    exact ⟨next :: p, w, .cons he hp, by simp [len], last⟩

private theorem all_sources_or_end {edges : List (Arc V)} {x y : V} {route : List V}
    (path : Walk edges x route y) {u : V} (mem : u ∈ x :: route) :
    (∃ v, (u,v) ∈ edges) ∨ u = y := by
  induction path with
  | nil => exact Or.inr (by simpa using mem)
  | @cons x v y rest he _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · exact Or.inl ⟨v, eq.symm ▸ he⟩
    · exact ih tail

/-- A nonempty balanced finite arc list contains a nonempty closed walk.
A walk longer than the list of possible departing vertices must repeat. -/
theorem has_closed_walk [DecidableEq V] {edges : List (Arc V)}
    (h : Balanced edges) (nonempty : edges ≠ []) :
    ∃ v p, Walk edges v p v ∧ p ≠ [] := by
  classical
  by_cases cycle : ∃ v p, Walk edges v p v ∧ p ≠ []
  · exact cycle
  · have simple {x y : V} {p : List V} (path : Walk edges x p y) : (x :: p).Nodup := by
      induction path with
      | nil => simp
      | @cons x v y p he tail ih =>
        refine List.nodup_cons.mpr ⟨?_, ih⟩
        intro mem
        obtain ⟨q, pre, _⟩ := prefix_of_mem tail mem
        exact cycle ⟨x, v :: q, .cons he pre, by simp⟩
    obtain ⟨⟨u,v⟩, incoming⟩ : ∃ e, e ∈ edges := by
      cases edges with
      | nil => exact False.elim (nonempty rfl)
      | cons e es => exact ⟨e, List.mem_cons_self⟩
    obtain ⟨p, w, path, length, a, last⟩ := walk_length_from_incoming h incoming edges.length
    have sub : ∀ x ∈ v :: p, x ∈ edges.map Prod.fst := by
      intro x hx
      have out : ∃ y, (x,y) ∈ edges := by
        rcases all_sources_or_end path hx with out | rfl
        · exact out
        · exact continue_walk h last
      obtain ⟨y, hy⟩ := out
      exact List.mem_map.mpr ⟨(x,y), hy, rfl⟩
    have count := Papers.Graph.subset_len (v :: p) (edges.map Prod.fst) (simple path) sub
    simp only [List.length_cons, List.length_map, length] at count
    omega

/-- Selecting a shortest nonempty closed walk gives a simple cycle:
the list of its destinations has no repetitions. -/
theorem simple_of_minimal_cycle [DecidableEq V] {edges : List (Arc V)}
    {v : V} {p : List V} (walk : Walk edges v p v) (nonempty : p ≠ [])
    (shortest : ∀ x q, Walk edges x q x → q ≠ [] → p.length ≤ q.length) :
    p.Nodup := by
  cases walk with
  | nil => exact False.elim (nonempty rfl)
  | @cons x y z rest he tail =>
    have smaller {s t : V} {q : List V} (h : Walk edges s q t) (lt : q.length < (y :: rest).length) :
        (s :: q).Nodup := by
      induction h with
      | nil => simp
      | @cons s u t q step sub ih =>
        apply List.nodup_cons.mpr
        constructor
        · intro mem
          obtain ⟨q', hq', len⟩ := prefix_of_mem sub mem
          have contradiction := shortest s (u :: q') (.cons step hq') (by simp)
          simp only [List.length_cons] at contradiction lt
          omega
        · apply ih
          simp only [List.length_cons] at lt ⊢
          omega
    exact smaller tail (by simp)

private theorem minimum_witness (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ k, P k ∧ ∀ j < k, ¬ P j := by
  classical
  suffices aux : ∀ n : Nat, (∃ k ≤ n, P k) → ∃ k, P k ∧ ∀ j < k, ¬ P j from
    aux n ⟨n, Nat.le_refl _, h⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨k, le, hk⟩
    have eq : k = 0 := by omega
    subst k
    exact ⟨0, hk, fun j lt => False.elim (Nat.not_lt_zero j lt)⟩
  | succ n ih =>
    intro some
    by_cases early : ∃ k ≤ n, P k
    · exact ih early
    · obtain ⟨k, le, hk⟩ := some
      have eq : k = n + 1 := by
        by_cases hEq : k = n + 1
        · exact hEq
        · exact False.elim (early ⟨k, by omega, hk⟩)
      subst k
      exact ⟨n + 1, hk, fun j lt hj => early ⟨j, by omega, hj⟩⟩

theorem exists_simple_cycle [DecidableEq V] {edges : List (Arc V)}
    (h : Balanced edges) (nonempty : edges ≠ []) :
    ∃ v p, Walk edges v p v ∧ p ≠ [] ∧ p.Nodup := by
  obtain ⟨v, p, path, nonemptyP⟩ := has_closed_walk h nonempty
  let P (n : Nat) := ∃ v p, Walk edges v p v ∧ p ≠ [] ∧ p.length = n
  obtain ⟨n, ⟨v, p, path, nonemptyP, len⟩, min⟩ :=
    minimum_witness P p.length ⟨v, p, path, nonemptyP, rfl⟩
  refine ⟨v, p, path, nonemptyP, simple_of_minimal_cycle path nonemptyP ?_⟩
  intro u q walk nq
  apply Nat.le_of_not_gt
  intro lt
  exact min q.length (by rwa [len] at lt) ⟨u, q, walk, nq, rfl⟩

def arcList (x : V) : List V → List (Arc V)
  | [] => []
  | y :: ys => (x,y) :: arcList y ys

@[simp] theorem length_arcList (x : V) (p : List V) : (arcList x p).length = p.length := by
  induction p generalizing x with
  | nil => rfl
  | cons y ys ih => simp [arcList, ih]

@[simp] theorem targets_arcList (x : V) (p : List V) : (arcList x p).map Prod.snd = p := by
  induction p generalizing x with
  | nil => rfl
  | cons y ys ih => simp [arcList, ih]

theorem arcs_nodup {x : V} {p : List V} (h : p.Nodup) : (arcList x p).Nodup := by
  induction p generalizing x with
  | nil => simp [arcList]
  | cons y ys ih =>
    obtain ⟨no, tail⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, ih tail⟩
    intro mem
    have h := List.mem_map_of_mem (f := Prod.snd) mem
    rw [targets_arcList] at h
    exact no h

theorem walk_arcs {edges : List (Arc V)} {x y : V} {p : List V} (path : Walk edges x p y) :
    ∀ e ∈ arcList x p, e ∈ edges := by
  induction path with
  | nil => simp [arcList]
  | cons he _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact he
    · exact ih e tail

theorem walk_mono {edges es : List (Arc V)} {x y : V} {p : List V}
    (path : Walk edges x p y) (sub : ∀ e ∈ edges, e ∈ es) : Walk es x p y := by
  induction path with
  | nil => exact .nil _
  | cons he _ ih => exact .cons (sub _ he) ih

private theorem divergence_of_walk [DecidableEq V] {edges : List (Arc V)}
    {x y : V} {p : List V} (path : Walk edges x p y) (v : V) :
    (outdeg (arcList x p) v : Int) - indeg (arcList x p) v =
      (if x = v then 1 else 0) - (if y = v then 1 else 0) := by
  induction path with
  | nil => simp [arcList, indeg, outdeg]
  | @cons x z y p _ _ ih =>
    unfold outdeg indeg at ih ⊢
    by_cases hx : x = v <;> by_cases hz : z = v <;>
      simp [arcList, List.countP_cons, hx, hz] at ih ⊢ <;> omega

theorem cycle_balanced [DecidableEq V] {edges : List (Arc V)}
    {x : V} {p : List V} (path : Walk edges x p x) : Balanced (arcList x p) := by
  intro v
  have div := divergence_of_walk path v
  simp only [Int.sub_self] at div
  omega

/-- Extract one copy of a simple cycle's arc list from the circulation.
Repeated arcs in the original list represent multiplicity. -/
private theorem extract_arcs [DecidableEq V] (xs ys : List (Arc V))
    (nd : xs.Nodup) (sub : ∀ e ∈ xs, e ∈ ys) :
    ∃ rest, ys.Perm (xs ++ rest) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys, .refl _⟩
  | cons a xs ih =>
    obtain ⟨no, tail⟩ := List.nodup_cons.mp nd
    letI : BEq (Arc V) := @instBEqOfDecidableEq (Arc V) inferInstance
    have out := List.perm_cons_erase (sub a List.mem_cons_self)
    have sub' : ∀ e ∈ xs, e ∈ ys.erase a := by
      intro e he
      have mem := out.mem_iff.mp (sub e (List.mem_cons_of_mem _ he))
      exact (List.mem_cons.mp mem).resolve_left (fun eq => no (eq ▸ he))
    obtain ⟨rest, p⟩ := ih (ys.erase a) tail sub'
    exact ⟨rest, out.trans (.cons a p)⟩

theorem count_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (test : α → Bool) :
    xs.countP test = ys.countP test := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [List.countP_cons, ih]
  | swap a b xs => cases test a <;> cases test b <;> simp_all [List.countP_cons, Nat.add_assoc] <;> omega
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem remainder_balanced [DecidableEq V] {edges cycle rest : List (Arc V)}
    (h : Balanced edges) (hcycle : Balanced cycle) (p : edges.Perm (cycle ++ rest)) :
    Balanced rest := by
  intro v
  have ih := h v
  have ch := hcycle v
  unfold indeg outdeg at *
  rw [count_perm p (fun e => e.2 == v), count_perm p (fun e => e.1 == v)] at ih
  simp only [List.countP_append] at ih
  omega

def IsCycleIn (edges es : List (Arc V)) : Prop :=
  ∃ x p, Walk edges x p x ∧ p ≠ [] ∧ p.Nodup ∧ es = arcList x p

/-- Integral circulation decomposition into directed simple cycles,
with each used arc appearing with its original multiplicity. -/
theorem decompose_circulation [DecidableEq V] (edges : List (Arc V)) (h : Balanced edges) :
    ∃ cycles : List (List (Arc V)),
      edges.Perm cycles.flatten ∧ ∀ es ∈ cycles, IsCycleIn edges es := by
  by_cases empty : edges = []
  · subst edges
    exact ⟨[], .nil, by simp⟩
  · obtain ⟨x, p, path, nonempty, simple⟩ := exists_simple_cycle h empty
    let cycle := arcList x p
    obtain ⟨rest, perm⟩ := extract_arcs cycle edges (arcs_nodup simple) (walk_arcs path)
    have balanced := remainder_balanced h (cycle_balanced path) perm
    have smaller : rest.length < edges.length := by
      have len := perm.length_eq
      have pos : 0 < p.length := by cases p <;> simp_all
      simp only [List.length_append, cycle, length_arcList] at len
      omega
    obtain ⟨cycles, pRest, hRest⟩ := decompose_circulation rest balanced
    refine ⟨cycle :: cycles, perm.trans (pRest.append_left cycle), ?_⟩
    intro es he
    rcases List.mem_cons.mp he with rfl | tail
    · exact ⟨x, p, path, nonempty, simple, rfl⟩
    · obtain ⟨y, q, inRest, nq, sq, eq⟩ := hRest es tail
      refine ⟨y, q, walk_mono inRest ?_, nq, sq, eq⟩
      exact fun a ha => perm.mem_iff.mpr (List.mem_append.mpr (Or.inr ha))
termination_by edges.length

end Papers.Circulation
