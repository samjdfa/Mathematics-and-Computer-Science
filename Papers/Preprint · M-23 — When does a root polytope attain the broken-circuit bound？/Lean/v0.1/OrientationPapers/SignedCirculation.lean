import OrientationPapers.Circulation

namespace Papers.Circulation

def reverseArc (e : Arc V) : Arc V := (e.2, e.1)

@[simp] theorem reverseArc_twice (e : Arc V) : reverseArc (reverseArc e) = e := by
  cases e; rfl

def copies (z : Int) (e : Arc V) : List (Arc V) :=
  if 0 ≤ z then List.replicate z.toNat e else List.replicate (-z).toNat (reverseArc e)

def signedCopies (original : List (Arc V)) (z : Arc V → Int) : List (Arc V) :=
  original.flatMap fun e => copies (z e) e

def divergence [DecidableEq V] (edges : List (Arc V)) (v : V) : Int :=
  (outdeg edges v : Int) - indeg edges v

def incidence [DecidableEq V] (e : Arc V) (v : V) : Int :=
  (if e.1 = v then 1 else 0) - (if e.2 = v then 1 else 0)

private theorem countP_replicated (f : α → Bool) (n : Nat) (a : α) :
    (List.replicate n a).countP f = if f a then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : f a = true <;> simp [List.replicate_succ, List.countP_cons, h, ih] <;> omega

/-- Reversing a negative difference produces a nonnegative arc list
with exactly the original signed incidence balance. -/
theorem divergence_copies [DecidableEq V] (z : Int) (e : Arc V) (v : V) :
    divergence (copies z e) v = z * incidence e v := by
  by_cases positive : 0 ≤ z
  · have cast : (z.toNat : Int) = z := Int.toNat_of_nonneg positive
    unfold copies divergence outdeg indeg incidence
    rw [if_pos positive, countP_replicated, countP_replicated]
    by_cases tail : e.1 = v <;> by_cases head : e.2 = v <;> simp [tail, head, cast]
  · have cast : ((-z).toNat : Int) = -z := Int.toNat_of_nonneg (by omega)
    unfold copies divergence outdeg indeg incidence
    rw [if_neg positive, countP_replicated, countP_replicated]
    by_cases tail : e.1 = v <;> by_cases head : e.2 = v <;>
      simp [reverseArc, tail, head, cast]

theorem divergence_append [DecidableEq V] (xs ys : List (Arc V)) (v : V) :
    divergence (xs ++ ys) v = divergence xs v + divergence ys v := by
  simp [divergence, outdeg, indeg, List.countP_append]
  omega

theorem divergence_signedCopies [DecidableEq V] (original : List (Arc V))
    (z : Arc V → Int) (v : V) :
    divergence (signedCopies original z) v = (original.map (fun e => z e * incidence e v)).sum := by
  induction original with
  | nil => simp [signedCopies, divergence, outdeg, indeg]
  | cons e es ih =>
    rw [signedCopies, List.flatMap_cons, List.map_cons, List.sum_cons, divergence_append,
      divergence_copies]
    change z e * incidence e v + divergence (signedCopies es z) v = _
    rw [ih]

theorem balanced_signed_difference [DecidableEq V] (original : List (Arc V))
    (old new : Arc V → Int)
    (sameNet : ∀ v, (original.map (fun e => old e * incidence e v)).sum =
      (original.map (fun e => new e * incidence e v)).sum) :
    Balanced (signedCopies original (fun e => old e - new e)) := by
  intro v
  have div := divergence_signedCopies original (fun e => old e - new e) v
  have diff (es : List (Arc V)) :
      (es.map (fun e => (old e - new e) * incidence e v)).sum =
        (es.map (fun e => old e * incidence e v)).sum -
          (es.map (fun e => new e * incidence e v)).sum := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [Int.sub_mul]
      omega
  rw [diff, sameNet v, Int.sub_self] at div
  unfold divergence at div
  omega

theorem mem_copy_cases {z : Int} {e a : Arc V} (h : a ∈ copies z e) :
    (a = e ∧ 0 < z) ∨ (a = reverseArc e ∧ z < 0) := by
  have mem {n : Nat} {x y : Arc V} (h : x ∈ List.replicate n y) : x = y ∧ 0 < n := by
    induction n with
    | zero => simp at h
    | succ n ih =>
      rw [List.replicate_succ] at h
      rcases List.mem_cons.mp h with eq | tail
      · exact ⟨eq, Nat.zero_lt_succ _⟩
      · exact ⟨(ih tail).1, Nat.zero_lt_succ _⟩
  unfold copies at h
  by_cases pos : 0 ≤ z
  · rw [if_pos pos] at h
    obtain ⟨eq, count⟩ := mem h
    have cast : (z.toNat : Int) = z := Int.toNat_of_nonneg pos
    exact Or.inl ⟨eq, by omega⟩
  · rw [if_neg pos] at h
    exact Or.inr ⟨(mem h).1, by omega⟩

/-- In an orientation of a simple graph, a forward copy of an original
arc cannot have come from the negative difference on its reverse. -/
theorem signedCopies_forward {original : List (Arc V)} {z : Arc V → Int}
    (oneDirection : ∀ e ∈ original, reverseArc e ∉ original)
    {e : Arc V} (orig : e ∈ original) (copied : e ∈ signedCopies original z) :
    0 < z e := by
  obtain ⟨a, ha, mem⟩ := List.mem_flatMap.mp copied
  rcases mem_copy_cases mem with ⟨eq, pos⟩ | ⟨eq, neg⟩
  · simpa [eq] using pos
  · exact False.elim (oneDirection a ha (eq ▸ orig))

theorem signedCopies_reverse {original : List (Arc V)} {z : Arc V → Int}
    (oneDirection : ∀ e ∈ original, reverseArc e ∉ original)
    {e : Arc V} (orig : e ∈ original) (copied : reverseArc e ∈ signedCopies original z) :
    z e < 0 := by
  obtain ⟨a, ha, mem⟩ := List.mem_flatMap.mp copied
  rcases mem_copy_cases mem with ⟨eq, pos⟩ | ⟨eq, neg⟩
  · exact False.elim (oneDirection e orig (eq.symm ▸ ha))
  · have same := congrArg reverseArc eq
    simp only [reverseArc_twice] at same
    simpa [same] using neg

/-- Apply the integral circulation decomposition to the signed
difference of two feasible net representations. -/
theorem signed_cycles [DecidableEq V] (original : List (Arc V)) (old new : Arc V → Int)
    (sameNet : ∀ v, (original.map (fun e => old e * incidence e v)).sum =
      (original.map (fun e => new e * incidence e v)).sum) :
    ∃ cycles : List (List (Arc V)),
      (signedCopies original (fun e => old e - new e)).Perm cycles.flatten ∧
      ∀ cycle ∈ cycles, IsCycleIn (signedCopies original (fun e => old e - new e)) cycle :=
  decompose_circulation _ (balanced_signed_difference original old new sameNet)

def signedMultiplicity [DecidableEq V] (xs : List (Arc V)) (e : Arc V) : Int :=
  (xs.countP (fun a => a == e) : Int) - xs.countP (fun a => a == reverseArc e)

theorem signedMultiplicity_append [DecidableEq V] (xs ys : List (Arc V)) (e : Arc V) :
    signedMultiplicity (xs ++ ys) e = signedMultiplicity xs e + signedMultiplicity ys e := by
  simp [signedMultiplicity, List.countP_append]
  omega

theorem signedMultiplicity_perm [DecidableEq V] {xs ys : List (Arc V)}
    (p : xs.Perm ys) (e : Arc V) :
    signedMultiplicity xs e = signedMultiplicity ys e := by
  unfold signedMultiplicity
  rw [count_perm p, count_perm p]

private theorem count_replicated_arc [DecidableEq V] (n : Nat) (a e : Arc V) :
    (List.replicate n a).countP (fun b => b == e) = if a = e then n else 0 := by
  rw [countP_replicated]
  by_cases eq : a = e <;> simp [eq]

theorem signedMultiplicity_copies_self [DecidableEq V] (z : Int) {e : Arc V}
    (distinct : reverseArc e ≠ e) : signedMultiplicity (copies z e) e = z := by
  unfold signedMultiplicity copies
  by_cases h : 0 ≤ z
  · rw [if_pos h, count_replicated_arc, count_replicated_arc, if_pos rfl,
      if_neg (Ne.symm distinct)]
    simp [Int.toNat_of_nonneg h]
  · rw [if_neg h, count_replicated_arc, count_replicated_arc, if_neg distinct, if_pos rfl]
    simp [Int.toNat_of_nonneg (show 0 ≤ -z by omega)]

theorem signedMultiplicity_copies_other [DecidableEq V] (z : Int) {a e : Arc V}
    (direct : a ≠ e) (reverse : a ≠ reverseArc e) :
    signedMultiplicity (copies z a) e = 0 := by
  have rev : reverseArc a ≠ e := by
    intro eq
    apply reverse
    simpa using congrArg reverseArc eq
  have rev' : reverseArc a ≠ reverseArc e := by
    intro eq
    apply direct
    simpa using congrArg reverseArc eq
  unfold signedMultiplicity copies
  split <;> simp only [count_replicated_arc, if_neg direct, if_neg reverse,
    if_neg rev, if_neg rev', Int.ofNat_zero, Int.sub_zero]

theorem signedMultiplicity_absent [DecidableEq V] (original : List (Arc V))
    (z : Arc V → Int) {e : Arc V} (absent : e ∉ original) (revAbsent : reverseArc e ∉ original) :
    signedMultiplicity (signedCopies original z) e = 0 := by
  induction original with
  | nil => rfl
  | cons a es ih =>
    have direct : a ≠ e := fun eq => absent (List.mem_cons.mpr (Or.inl eq.symm))
    have reverse : a ≠ reverseArc e := fun eq => revAbsent (List.mem_cons.mpr (Or.inl eq.symm))
    rw [signedCopies, List.flatMap_cons, signedMultiplicity_append,
      signedMultiplicity_copies_other _ direct reverse]
    change 0 + signedMultiplicity (signedCopies es z) e = 0
    rw [ih (fun h => absent (List.mem_cons_of_mem _ h))
        (fun h => revAbsent (List.mem_cons_of_mem _ h)), Int.add_zero]

/-- On the original oriented arcs, counting forward copies minus
backward copies recovers the integer difference exactly. -/
theorem recover_signed_difference [DecidableEq V] {original : List (Arc V)}
    (nd : original.Nodup) (oneDirection : ∀ e ∈ original, reverseArc e ∉ original)
    (z : Arc V → Int) {e : Arc V} (he : e ∈ original) :
    signedMultiplicity (signedCopies original z) e = z e := by
  induction original with
  | nil => simp at he
  | cons a es ih =>
    obtain ⟨absent, nd'⟩ := List.nodup_cons.mp nd
    rw [signedCopies, List.flatMap_cons, signedMultiplicity_append]
    change signedMultiplicity (copies (z a) a) e + signedMultiplicity (signedCopies es z) e = z e
    rcases List.mem_cons.mp he with same | tail
    · subst a
      have reverse := oneDirection e List.mem_cons_self
      have ne : reverseArc e ≠ e := fun eq => reverse (eq.symm ▸ List.mem_cons_self)
      rw [signedMultiplicity_copies_self _ ne, signedMultiplicity_absent es z absent
        (fun h => reverse (List.mem_cons_of_mem _ h)), Int.add_zero]
    · have direct : a ≠ e := fun eq => absent (eq.symm ▸ tail)
      have reverse : a ≠ reverseArc e := fun eq =>
        oneDirection e (List.mem_cons_of_mem _ tail) (eq ▸ List.mem_cons_self)
      rw [signedMultiplicity_copies_other _ direct reverse, ih nd'
        (fun e he => fun h => oneDirection e (List.mem_cons_of_mem _ he)
          (List.mem_cons_of_mem _ h)) tail, Int.zero_add]

private theorem signedMultiplicity_flatten [DecidableEq V] (cycles : List (List (Arc V)))
    (e : Arc V) :
    signedMultiplicity cycles.flatten e = (cycles.map (fun c => signedMultiplicity c e)).sum := by
  induction cycles with
  | nil => rfl
  | cons c cs ih =>
    change signedMultiplicity (c ++ cs.flatten) e =
      (signedMultiplicity c e :: (cs.map (fun d => signedMultiplicity d e))).sum
    rw [signedMultiplicity_append, List.sum_cons, ih]

theorem signed_cycles_coefficients [DecidableEq V] {original : List (Arc V)}
    (nd : original.Nodup) (oneDirection : ∀ e ∈ original, reverseArc e ∉ original)
    (old new : Arc V → Int)
    (sameNet : ∀ v, (original.map (fun e => old e * incidence e v)).sum =
      (original.map (fun e => new e * incidence e v)).sum) :
    ∃ cycles : List (List (Arc V)),
      (∀ e ∈ original, old e - new e = (cycles.map (fun c => signedMultiplicity c e)).sum) ∧
      (∀ c ∈ cycles, IsCycleIn (signedCopies original (fun e => old e - new e)) c ∧
        ∀ e ∈ original, 0 < signedMultiplicity c e → 0 < old e - new e) := by
  obtain ⟨cycles, perm, each⟩ := signed_cycles original old new sameNet
  refine ⟨cycles, ?_, ?_⟩
  · intro e he
    rw [← signedMultiplicity_flatten cycles e, ← signedMultiplicity_perm perm e,
      recover_signed_difference nd oneDirection _ he]
  · intro c hc
    refine ⟨each c hc, ?_⟩
    intro e he positive
    have count : 0 < c.countP (fun a => a == e) := by
      unfold signedMultiplicity at positive
      omega
    obtain ⟨a, ha, same⟩ := (countP_pos _ _).mp count
    have eq : a = e := by simpa using same
    subst a
    obtain ⟨v, route, walk, _, _, hc'⟩ := each c hc
    rw [hc'] at ha
    exact signedCopies_forward oneDirection he (walk_arcs walk e ha)

end Papers.Circulation
