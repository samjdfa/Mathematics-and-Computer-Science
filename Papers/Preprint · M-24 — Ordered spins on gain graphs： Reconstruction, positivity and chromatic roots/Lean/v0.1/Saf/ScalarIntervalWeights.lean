import Saf.MarkerCycles

open scoped BigOperators

namespace Saf.Scalar

variable {A V E G : Type*} [PartialOrder A] [Fintype A] [DecidableLE A] [Group G]
  [Fintype E] [Fintype V]

private def StrictMarked {v : Anchors A → ℕ} (x y : Marked v) := MarkedLE x y ∧ x ≠ y

noncomputable def intervalCode {v : Anchors A → ℕ} (code : Anchors A → ℕ) (x y : Marked v) : ℕ := by
  classical
  exact if StrictMarked x y then
    if h : upper x < lower y then code ⟨(upper x,lower y),h⟩ else 0
  else 0

/-- Only the two forced anchors are used to decide whether an arc is recorded. -/
theorem intervalCode_of_lt {v : Anchors A → ℕ} (code : Anchors A → ℕ)
    {x y : Marked v} (h : upper x < lower y) :
    intervalCode code x y = code ⟨(upper x,lower y),h⟩ := by
  classical
  have hn : x ≠ y := by
    intro he
    subst y
    exact h.not_ge (lower_le_upper x)
  simp [intervalCode,StrictMarked,show MarkedLE x y from Or.inr h.le,hn,h]

theorem intervalCode_of_not_lt {v : Anchors A → ℕ} (code : Anchors A → ℕ)
    {x y : Marked v} (h : ¬ upper x < lower y) :
    intervalCode code x y = 0 := by
  classical
  simp [intervalCode,h]

noncomputable def intervalError {v : Anchors A → ℕ} (x y : Marked v) : ℕ := by
  classical
  exact if x=y then 1 else
    if MarkedLE x y then markerIndicator x+markerIndicator y+
      (if upper x=lower y then 1 else 0) else 0

theorem interval_error_bound {v : Anchors A → ℕ} (x y : Marked v) :
    intervalError x y ≤ 3 := by
  classical
  unfold intervalError
  split <;> try omega
  split <;> try omega
  split <;> cases x <;> cases y <;> simp [markerIndicator]

/-- The code and error reproduce the whole interval length modulo
the radix. Equal and incomparable pairs are included. -/
theorem interval_split_residue {v : Anchors A → ℕ} (code : Anchors A → ℕ)
    (B M : ℕ) (hBase : ∀ p : Anchors A,
      (markedIntervalCount (v := v) (.inl p.val.1) (.inl p.val.2) : ZMod M) =
        (B:ZMod M)*code p)
    (x y : Marked v) :
    (markedIntervalCount x y : ZMod M) =
      (B:ZMod M)*intervalCode code x y+intervalError x y := by
  classical
  by_cases h : x=y
  · subst y
    simp [intervalCode,intervalError,StrictMarked,marked_interval_self]
  · by_cases hxy : MarkedLE x y
    · have hxy' := hxy.resolve_left h
      rcases lt_or_eq_of_le hxy' with hlt | heq
      · rw [interval_count_with_endpoints x y hxy h]
        push_cast
        rw [hBase ⟨(upper x,lower y),hlt⟩]
        simp [intervalCode,intervalError,StrictMarked,hxy,h,hlt,hlt.ne,add_assoc]
      · rw [interval_count_with_endpoints x y hxy h,heq,marked_interval_self]
        simp [intervalCode,intervalError,StrictMarked,hxy,h,heq]
        ring
    · have hno : IsEmpty {z : Marked v // InInterval x y z} := by
        letI := markerOrder v
        exact ⟨fun z => hxy ((show x ≤ z.val from z.property.1).trans z.property.2)⟩
      letI := hno
      simp [intervalCode,intervalError,StrictMarked,hxy,h,markedIntervalCount]

private theorem cycle_preserves_code_error {v : Anchors A → ℕ} (p : ℕ) [NeZero p]
    (h : ∀ a, p ∣ v a) (c : Anchors A → ℕ) (x y : Marked v) (s : ZMod p) :
    intervalCode c (cycleMarkers p v h x s) (cycleMarkers p v h y s) = intervalCode c x y ∧
      intervalError (cycleMarkers p v h x s) (cycleMarkers p v h y s) = intervalError x y := by
  classical
  have eq : cycleMarkers p v h x s = cycleMarkers p v h y s ↔ x=y := by
    constructor
    · intro hh
      have H := congrArg (fun t => cycleMarkers p v h t (-s)) hh
      simpa [cycleMarkers_add] using H
    · exact fun h => congrArg (fun t => cycleMarkers p v _ t s) h
  have le := cycleMarkers_le p v h x y s
  have ha (z : Marked v) : markerIndicator (cycleMarkers p v h z s) = markerIndicator z := by
    cases z <;> rfl
  have hl (z : Marked v) : lower (cycleMarkers p v h z s) = lower z := by cases z <;> rfl
  have hu (z : Marked v) : upper (cycleMarkers p v h z s) = upper z := by cases z <;> rfl
  constructor
  · unfold intervalCode StrictMarked
    simp [eq,le,hl,hu]
  · simp [intervalError,eq,le,ha,hl,hu]

variable (D : GainDigraph V E G) (A₀ : RightAction G A)
  {v : Anchors A → ℕ} (hv : ∀ a g, v (actedAnchors A₀ a g) = v a)

noncomputable def totalCode (code : Anchors A → ℕ) (f : V → Marked v) : ℕ :=
  ∑ e : E, intervalCode code (markedAct A₀ v hv (f (D.tail e)) (D.gain e)) (f (D.head e))

noncomputable def totalError (f : V → Marked v) : ℕ :=
  ∑ e : E, intervalError (markedAct A₀ v hv (f (D.tail e)) (D.gain e)) (f (D.head e))

noncomputable def totalLength (f : V → Marked v) : ℕ :=
  ∑ e : E, markedIntervalCount (markedAct A₀ v hv (f (D.tail e)) (D.gain e)) (f (D.head e))

theorem assignment_residue (code : Anchors A → ℕ) (B M : ℕ)
    (hBase : ∀ p : Anchors A,
      (markedIntervalCount (v := v) (.inl p.val.1) (.inl p.val.2) : ZMod M) =
        (B:ZMod M)*code p)
    (f : V → Marked v) :
    (totalLength D A₀ hv f : ZMod M) =
      (B:ZMod M)*totalCode D A₀ hv code f + totalError D A₀ hv f ∧
      totalError D A₀ hv f ≤ 3*Fintype.card E := by
  classical
  constructor
  · unfold totalLength totalCode totalError
    push_cast
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => interval_split_residue code B M hBase _ _)
  · unfold totalError
    have h := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) =>
      interval_error_bound (markedAct A₀ v hv (f (D.tail e)) (D.gain e)) (f (D.head e)))
    simpa [mul_comm] using h

theorem assignment_cycle_invariant (code : Anchors A → ℕ) (p : ℕ) [NeZero p]
    (h : ∀ a, p ∣ v a) (f : V → Marked v) (s : ZMod p) :
    let moved := fun x => cycleMarkers p v h (f x) s
    totalCode D A₀ hv code moved = totalCode D A₀ hv code f ∧
      totalError D A₀ hv moved = totalError D A₀ hv f := by
  dsimp only
  constructor
  · unfold totalCode
    exact Finset.sum_congr rfl (fun e _ => by
      rw [← cycleMarkers_commute A₀ p v hv h]
      exact (cycle_preserves_code_error p h code
        (markedAct A₀ v hv (f (D.tail e)) (D.gain e)) (f (D.head e)) s).1)
  · unfold totalError
    exact Finset.sum_congr rfl (fun e _ => by
      rw [← cycleMarkers_commute A₀ p v hv h]
      exact (cycle_preserves_code_error p h code
        (markedAct A₀ v hv (f (D.tail e)) (D.gain e)) (f (D.head e)) s).2)

/-- Every folded digit class loses exactly the marker-image
contribution when reduced modulo p. -/
theorem folded_marker_contribution_zero (code : Anchors A → ℕ) (p k : ℕ) [NeZero p]
    (h : ∀ a, p ∣ v a) :
    letI : Fintype (MarkerAssignments V v) := Fintype.ofFinite _
    ∑ f : MarkerAssignments V v,
      if totalCode D A₀ hv code f.val = k then (2:ZMod p)^totalError D A₀ hv f.val else 0 = 0 := by
  classical
  apply marker_assignments_cancel p v h _
  intro f s
  have he := assignment_cycle_invariant D A₀ hv code p h f.val s.toAdd
  change (if totalCode D A₀ hv code (fun x => cycleMarkers p v h (f.val x) s.toAdd) = k
      then (2:ZMod p)^totalError D A₀ hv (fun x => cycleMarkers p v h (f.val x) s.toAdd) else 0) = _
  rw [he.1,he.2]

end Saf.Scalar
