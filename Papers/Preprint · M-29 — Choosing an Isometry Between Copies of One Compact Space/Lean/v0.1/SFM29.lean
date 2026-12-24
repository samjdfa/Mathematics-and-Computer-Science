namespace SFM29

abbrev Word := List Bool

/-- Node-dependent flips in the full binary tree. The first argument to flip
records the source prefix, in the usual left-to-right order. -/
def mapFrom (flip : Word → Bool) (initial : Word) : Word → Word
  | [] => []
  | b :: rest => (b ^^ flip initial) :: mapFrom flip (initial ++ [b]) rest

def unmapFrom (flip : Word → Bool) (initial : Word) : Word → Word
  | [] => []
  | c :: rest =>
    let b := c ^^ flip initial
    b :: unmapFrom flip (initial ++ [b]) rest

private theorem flip_twice (b f : Bool) : ((b ^^ f) ^^ f) = b := by
  cases b <;> cases f <;> rfl

theorem unmap_map (flip : Word → Bool) (initial w : Word) :
    unmapFrom flip initial (mapFrom flip initial w) = w := by
  induction w generalizing initial with
  | nil => rfl
  | cons b rest ih =>
    change ((b ^^ flip initial) ^^ flip initial) ::
      unmapFrom flip (initial ++ [(b ^^ flip initial) ^^ flip initial])
        (mapFrom flip (initial ++ [b]) rest) = b :: rest
    rw [flip_twice, ih]

theorem map_unmap (flip : Word → Bool) (initial w : Word) :
    mapFrom flip initial (unmapFrom flip initial w) = w := by
  induction w generalizing initial with
  | nil => rfl
  | cons b rest ih =>
    change ((b ^^ flip initial) ^^ flip initial) ::
      mapFrom flip (initial ++ [b ^^ flip initial])
        (unmapFrom flip (initial ++ [b ^^ flip initial]) rest) = b :: rest
    rw [flip_twice, ih]

theorem map_take (flip : Word → Bool) (initial w : Word) (n : Nat) :
    (mapFrom flip initial w).take n = mapFrom flip initial (w.take n) := by
  induction w generalizing initial n with
  | nil => cases n <;> rfl
  | cons b rest ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [mapFrom, List.take_succ_cons, ih]

/-- Every level of the map preserves and reflects agreement on a prefix. -/
theorem prefix_agreement (flip : Word → Bool) (u v : Word) (n : Nat) :
    (mapFrom flip [] u).take n = (mapFrom flip [] v).take n ↔ u.take n = v.take n := by
  rw [map_take, map_take]
  constructor
  · intro equality
    simpa only [unmap_map] using congrArg (unmapFrom flip []) equality
  · intro equality
    exact congrArg (mapFrom flip []) equality

abbrev Stream := Nat → Bool

def prefixOf (x : Stream) : Nat → Word
  | 0 => []
  | n + 1 => prefixOf x n ++ [x n]

def mapStream (flip : Word → Bool) (x : Stream) : Stream :=
  fun n => x n ^^ flip (prefixOf x n)

theorem map_append_bit (flip : Word → Bool) (initial w : Word) (b : Bool) :
    mapFrom flip initial (w ++ [b]) =
      mapFrom flip initial w ++ [b ^^ flip (initial ++ w)] := by
  induction w generalizing initial with
  | nil => simp [mapFrom]
  | cons c rest ih =>
    simp only [List.cons_append, mapFrom, ih, List.append_assoc, List.singleton_append,
      List.nil_append]

theorem map_stream_prefix (flip : Word → Bool) (x : Stream) (n : Nat) :
    prefixOf (mapStream flip x) n = mapFrom flip [] (prefixOf x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixOf, map_append_bit, mapStream, List.nil_append, ih]

/-- The induced map on streams preserves exactly the occupied prefix agreement
relations, which determine their first-disagreement distance. -/
theorem stream_prefix_agreement (flip : Word → Bool) (x y : Stream) (n : Nat) :
    prefixOf (mapStream flip x) n = prefixOf (mapStream flip y) n ↔
      prefixOf x n = prefixOf y n := by
  rw [map_stream_prefix, map_stream_prefix]
  constructor
  · intro equality
    simpa only [unmap_map] using congrArg (unmapFrom flip []) equality
  · intro equality
    exact congrArg (mapFrom flip []) equality

def unmapStream (flip : Word → Bool) (y : Stream) : Stream :=
  fun n => y n ^^ flip (unmapFrom flip [] (prefixOf y n))

theorem unmap_append_bit (flip : Word → Bool) (initial w : Word) (b : Bool) :
    unmapFrom flip initial (w ++ [b]) =
      unmapFrom flip initial w ++ [b ^^ flip (initial ++ unmapFrom flip initial w)] := by
  induction w generalizing initial with
  | nil => simp [unmapFrom]
  | cons c rest ih =>
    simp only [List.cons_append, unmapFrom, ih, List.append_assoc, List.singleton_append,
      List.nil_append]

theorem unmap_stream_prefix (flip : Word → Bool) (y : Stream) (n : Nat) :
    prefixOf (unmapStream flip y) n = unmapFrom flip [] (prefixOf y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixOf, unmap_append_bit, unmapStream, List.nil_append, ih]

theorem unmap_map_stream (flip : Word → Bool) (x : Stream) :
    unmapStream flip (mapStream flip x) = x := by
  funext n
  simp only [unmapStream, map_stream_prefix, unmap_map, mapStream, flip_twice]

theorem map_unmap_stream (flip : Word → Bool) (y : Stream) :
    mapStream flip (unmapStream flip y) = y := by
  funext n
  simp only [mapStream, unmap_stream_prefix, unmapStream, flip_twice]

private theorem prefix_congr {x y : Stream} {n : Nat}
    (agree : ∀ i < n, x i = y i) : prefixOf x n = prefixOf y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixOf]
    rw [ih (fun i hi => agree i (Nat.lt.step hi)), agree n (Nat.lt_succ_self _)]

/-- Every first-disagreement index survives the induced stream bijection. -/
theorem first_difference_preserved (flip : Word → Bool) {x y : Stream} (n : Nat)
    (agree : ∀ i < n, x i = y i) (different : x n ≠ y n) :
    (∀ i < n, mapStream flip x i = mapStream flip y i) ∧
      mapStream flip x n ≠ mapStream flip y n := by
  constructor
  · intro i hi
    simp only [mapStream, agree i hi,
      prefix_congr (fun j hj => agree j (Nat.lt_trans hj hi))]
  · intro equality
    have same := prefix_congr agree
    change (x n ^^ flip (prefixOf x n)) = (y n ^^ flip (prefixOf y n)) at equality
    rw [same] at equality
    apply different
    simpa only [flip_twice] using congrArg (fun b => b ^^ flip (prefixOf y n)) equality

end SFM29
