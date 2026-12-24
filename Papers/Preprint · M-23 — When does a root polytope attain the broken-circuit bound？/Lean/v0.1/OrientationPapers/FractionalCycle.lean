import OrientationPapers.FlowRounding

namespace Papers.Circulation

variable {V : Type}

theorem walk_append_route {edges : List (Arc V)} {x y z : V} {p q : List V}
    (hp : Walk edges x p y) (hq : Walk edges y q z) : Walk edges x (p ++ q) z := by
  revert hq
  induction hp with
  | nil => exact id
  | cons he _ ih => exact fun hq => .cons he (ih hq)

theorem route_prefix {edges : List (Arc V)} {x y z : V} {route : List V}
    (walk : Walk edges x route y) (mem : z ∈ route) :
    ∃ before after, route = before ++ after ∧ Walk edges x before z ∧ before ≠ [] := by
  induction walk with
  | nil => simp at mem
  | @cons x v y rest first tail ih =>
    rcases List.mem_cons.mp mem with eq | mem
    · subst z
      exact ⟨[v], rest, rfl, .cons first (.nil _), by simp⟩
    · obtain ⟨a, b, eq, path, _⟩ := ih mem
      exact ⟨v :: a, b, congrArg (List.cons v) eq, .cons first path, by simp⟩

private theorem route_vertices {edges : List (Arc V)} {x y : V} {route : List V}
    (walk : Walk edges x route y) :
    ∀ z ∈ route, z ∈ edges.map Prod.snd := by
  induction walk with
  | nil => simp
  | @cons x v y rest first tail ih =>
    intro z mem
    rcases List.mem_cons.mp mem with eq | hz
    · exact List.mem_map.mpr ⟨(x, v), first, eq.symm⟩
    · exact ih z hz

private theorem bounded_maximum (P : Nat → Prop) (bound : Nat)
    (existsP : ∃ a ≤ bound, P a) :
    ∃ a ≤ bound, P a ∧ ∀ b ≤ bound, P b → b ≤ a := by
  classical
  induction bound with
  | zero =>
    obtain ⟨k, le, hk⟩ := existsP
    have eq : k = 0 := by omega
    subst k
    exact ⟨0, Nat.le_refl _, hk, fun _ hb _ => hb⟩
  | succ n ih =>
    by_cases edge : P (n + 1)
    · exact ⟨n + 1, Nat.le_refl _, edge, fun _ hb _ => hb⟩
    · have witness : ∃ a ≤ n, P a := by
        obtain ⟨k, le, hk⟩ := existsP
        by_cases eq : k = n + 1
        · exact False.elim (edge (eq ▸ hk))
        · exact ⟨k, by omega, hk⟩
      obtain ⟨a, ha, hpa, max⟩ := ih witness
      refine ⟨a, Nat.le_trans ha (Nat.le_succ _), hpa, ?_⟩
      intro b hb hpb
      by_cases eq : b = n + 1
      · exact False.elim (edge (eq ▸ hpb))
      · exact max b (by omega) hpb

/-- A finite loopless undirected graph with no leaf at a nonisolated
vertex has a simple cycle. It comes with an arc whose reverse is absent
from the route, which certifies a nonzero signed circulation. -/
theorem nonbacktracking_cycle [DecidableEq V] (edges : List (Arc V))
    (loopless : ∀ x, (x, x) ∉ edges)
    (symmetric : ∀ x y, (x, y) ∈ edges → (y, x) ∈ edges)
    (another : ∀ x y, (x, y) ∈ edges → ∃ z, z ≠ y ∧ (x, z) ∈ edges)
    (inhabited : ∃ x y, (x, y) ∈ edges) :
    ∃ cycle a, IsCycleIn edges cycle ∧ a ∈ cycle ∧ reverseArc a ∉ cycle := by
  classical
  let P (n : Nat) := ∃ x y p, Walk edges x p y ∧ (x :: p).Nodup ∧ p.length = n ∧ 0 < n
  have bound {x y : V} {p : List V} (path : Walk edges x p y) (nd : (x :: p).Nodup) :
      p.length ≤ edges.length := by
    have h := Papers.Graph.subset_len p (edges.map Prod.snd)
      (List.nodup_cons.mp nd).2 (route_vertices path)
    simpa using h
  obtain ⟨x, y, he⟩ := inhabited
  have ne : x ≠ y := by intro eq; subst y; exact loopless x he
  have first : Walk edges x [y] y := .cons he (.nil _)
  have simple : (x :: [y]).Nodup := by simp [ne]
  obtain ⟨n, _, hn, max⟩ := bounded_maximum P edges.length
    ⟨1, bound first simple, x, y, [y], first, simple, rfl, Nat.zero_lt_succ _⟩
  obtain ⟨x, y, p, path, nd, length, positive⟩ := hn
  cases path with
  | nil => simp at length; omega
  | @cons x v y p front tail =>
    obtain ⟨z, zv, xz⟩ := another x v front
    have zx : z ≠ x := by intro eq; subst z; exact loopless x xz
    have zmem : z ∈ v :: p := by
      apply Classical.byContradiction
      intro absent
      have bigger : Walk edges z (x :: v :: p) y := .cons (symmetric _ _ xz) (.cons front tail)
      have simple' : (z :: x :: v :: p).Nodup :=
        List.nodup_cons.mpr ⟨fun mem => (List.mem_cons.mp mem).elim zx absent, nd⟩
      have length' : (x :: v :: p).length = n + 1 := by simpa [length]
      have hp : P (n + 1) := ⟨z, y, x :: v :: p, bigger, simple', length', by omega⟩
      have le := max (n + 1) (by simpa [length'] using bound bigger simple') hp
      omega
    have inTail : z ∈ p := (List.mem_cons.mp zmem).resolve_left zv
    obtain ⟨a, rest, eq, start, aNe⟩ := route_prefix tail inTail
    let route := v :: (a ++ [x])
    have circle : Walk edges x route x := .cons front
      (walk_append_route start (.cons (symmetric _ _ xz) (.nil _)))
    have subset : (v :: a).Nodup := by
      have old := (List.nodup_cons.mp nd).2
      rw [eq, ← List.cons_append] at old
      exact (List.sublist_append_left (v :: a) rest).nodup old
    have omitted : x ∉ v :: a := by
      intro mem
      apply (List.nodup_cons.mp nd).1
      rw [eq, ← List.cons_append]
      exact List.mem_append.mpr (Or.inl mem)
    have distinct : route.Nodup := by
      unfold route
      rw [← List.cons_append]
      exact Papers.Graph.append_nd _ _ subset (by simp) (fun w hw hw' => by
        have h : w = x := by simpa using hw'
        exact omitted (h ▸ hw))
    have lastArc {x y : V} {a : List V} (path : Walk edges x a y) {z : V} :
        (y, z) ∈ arcList x (a ++ [z]) := by
      induction path with
      | nil => simp [arcList]
      | cons _ _ ih => exact List.mem_cons_of_mem _ ih
    have tailNoX : x ∉ v :: a := omitted
    have noDeparture {w : V} {s : List V} {b : Arc V}
        (h : b ∈ arcList w s) : b.1 ∈ w :: s := by
      induction s generalizing w with
      | nil => simp [arcList] at h
      | cons g gs ih =>
        rcases List.mem_cons.mp h with rfl | tail
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih tail)
    have tailNoDeparture (h : (x, z) ∈ arcList v (a ++ [x])) : False := by
      have aux (j : V) (xs : List V) (hm : x ∉ j :: xs) : (x, z) ∉ arcList j (xs ++ [x]) := by
        induction xs generalizing j with
        | nil =>
          intro h
          have eq : (x,z) = (j,x) := by simpa [arcList] using h
          exact zx (congrArg Prod.snd eq)
        | cons i is ih =>
          intro h
          rcases List.mem_cons.mp h with eq | rest
          · exact hm (List.mem_cons.mpr (Or.inl (congrArg Prod.fst eq)))
          · exact ih i (fun hi => hm (List.mem_cons_of_mem _ hi)) rest
      exact aux v a tailNoX h
    refine ⟨arcList x route, (z, x), ⟨x, route, circle, by simp [route], distinct, rfl⟩,
      List.mem_cons_of_mem _ (lastArc start), ?_⟩
    intro mem
    rcases List.mem_cons.mp mem with eq | rest
    · exact zv (congrArg Prod.snd eq)
    · exact tailNoDeparture rest

end Papers.Circulation
