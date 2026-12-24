import Saf.RowIntervalCodes

open scoped BigOperators

namespace Saf.Scalar

variable {A V : Type*} [PartialOrder A]

private noncomputable def phaseMove (p : ℕ) [NeZero p] {n : ℕ} (h : p ∣ n)
    (i : Fin n) (s : ZMod p) : Fin n :=
  ⟨(i.val/p)*p+((i.val : ZMod p)+s).val,by
    have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    obtain ⟨k,rfl⟩ := h
    have hi : i.val/p < k := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using i.isLt)
    have hr := ZMod.val_lt ((i.val : ZMod p)+s)
    have hh := Nat.mul_le_mul_right p (show i.val/p+1 ≤ k from hi)
    rw [Nat.add_mul,one_mul] at hh
    rw [Nat.mul_comm p k]
    omega⟩

private theorem phaseMove_block (p : ℕ) [NeZero p] {n : ℕ} (h : p ∣ n)
    (i : Fin n) (s : ZMod p) : (phaseMove p h i s).val/p = i.val/p := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let a := ((i.val : ZMod p)+s).val
  have ha : a < p := ZMod.val_lt _
  change (i.val/p*p+a)/p = i.val/p
  rw [Nat.add_comm (i.val/p*p) a,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt ha,zero_add]

private theorem phaseMove_phase (p : ℕ) [NeZero p] {n : ℕ} (h : p ∣ n)
    (i : Fin n) (s : ZMod p) : ((phaseMove p h i s).val : ZMod p) = (i.val : ZMod p)+s := by
  change ((i.val/p*p+((i.val : ZMod p)+s).val:ℕ):ZMod p) = _
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,ZMod.natCast_zmod_val]

private theorem phaseMove_zero (p : ℕ) [NeZero p] {n : ℕ} (h : p ∣ n)
    (i : Fin n) : phaseMove p h i 0 = i := by
  apply Fin.ext
  change (i.val/p)*p+((i.val : ZMod p)+0).val = i.val
  rw [add_zero,ZMod.val_natCast,Nat.mul_comm,add_comm,Nat.mod_add_div]

private theorem phaseMove_add (p : ℕ) [NeZero p] {n : ℕ} (h : p ∣ n)
    (i : Fin n) (s t : ZMod p) :
    phaseMove p h (phaseMove p h i s) t = phaseMove p h i (s+t) := by
  apply Fin.ext
  change (phaseMove p h i s).val/p*p+
    (((phaseMove p h i s).val:ZMod p)+t).val = i.val/p*p+((i.val:ZMod p)+(s+t)).val
  rw [phaseMove_block,phaseMove_phase,add_assoc]

private theorem phaseMove_free (p : ℕ) [NeZero p] {n : ℕ} (h : p ∣ n)
    (i : Fin n) (s : ZMod p) (he : phaseMove p h i s = i) : s = 0 := by
  have q := phaseMove_phase p h i s
  rw [he] at q
  exact add_left_cancel (q.symm.trans (add_zero _).symm)

noncomputable def cycleMarkers (p : ℕ) [NeZero p] (v : Anchors A → ℕ)
    (h : ∀ a, p ∣ v a) (x : Marked v) (s : ZMod p) : Marked v :=
  x.elim Sum.inl (fun m => .inr ⟨m.1,phaseMove p (h m.1) m.2 s⟩)

@[simp] theorem cycleMarkers_zero (p : ℕ) [NeZero p] (v : Anchors A → ℕ)
    (h : ∀ a, p ∣ v a) (x : Marked v) : cycleMarkers p v h x 0 = x := by
  rcases x with a | ⟨a,i⟩
  · rfl
  · simp [cycleMarkers,phaseMove_zero]

theorem cycleMarkers_add (p : ℕ) [NeZero p] (v : Anchors A → ℕ)
    (h : ∀ a, p ∣ v a) (x : Marked v) (s t : ZMod p) :
    cycleMarkers p v h (cycleMarkers p v h x s) t = cycleMarkers p v h x (s+t) := by
  rcases x with a | ⟨a,i⟩
  · rfl
  · simp [cycleMarkers,phaseMove_add]

theorem cycleMarkers_free_on_marker (p : ℕ) [NeZero p] (v : Anchors A → ℕ)
    (h : ∀ a, p ∣ v a) (m : Σ a : Anchors A, Fin (v a)) (s : ZMod p)
    (heq : cycleMarkers p v h (.inr m) s = .inr m) : s = 0 := by
  obtain ⟨a,i⟩ := m
  have he := congrArg (fun a : Σ a : Anchors A, Fin (v a) => a.2.val) (Sum.inr.inj heq)
  exact phaseMove_free p (h a) i s (Fin.ext he)

theorem cycleMarkers_le (p : ℕ) [NeZero p] (v : Anchors A → ℕ)
    (h : ∀ a, p ∣ v a) (x y : Marked v) (s : ZMod p) :
    MarkedLE (cycleMarkers p v h x s) (cycleMarkers p v h y s) ↔ MarkedLE x y := by
  have hinj : Function.Injective (fun x => cycleMarkers p v h x s) := by
    intro x y he
    have H := congrArg (fun x => cycleMarkers p v h x (-s)) he
    simpa [cycleMarkers_add] using H
  have hL (z : Marked v) : lower (cycleMarkers p v h z s) = lower z := by cases z <;> rfl
  have hU (z : Marked v) : upper (cycleMarkers p v h z s) = upper z := by cases z <;> rfl
  simp only [MarkedLE,hL,hU,hinj.eq_iff]

theorem cycleMarkers_commute {G : Type*} [Group G] (B : RightAction G A)
    (p : ℕ) [NeZero p] (v : Anchors A → ℕ) (hv : ∀ a g, v (actedAnchors B a g) = v a)
    (h : ∀ a, p ∣ v a) (x : Marked v) (s : ZMod p) (g : G) :
    cycleMarkers p v h (markedAct B v hv x g) s =
      markedAct B v hv (cycleMarkers p v h x s) g := by
  cases x with
  | inl _ => rfl
  | inr m =>
    obtain ⟨a,i⟩ := m
    apply congrArg Sum.inr
    apply congrArg (Sigma.mk (actedAnchors B a g))
    apply Fin.ext
    rfl

def UsesMarker {v : Anchors A → ℕ} (f : V → Marked v) : Prop :=
  ∃ u, ∃ m : Σ a : Anchors A, Fin (v a), f u = .inr m

abbrev MarkerAssignments (V : Type*) (v : Anchors A → ℕ) :=
  {f : V → Marked v // UsesMarker f}

/-- Cycling the phase of every marker gives a free action on all
assignments using a marker. The action fixes all base image points. -/
noncomputable def markerAssignmentAction (p : ℕ) [NeZero p] (V : Type*)
    (v : Anchors A → ℕ) (h : ∀ a, p ∣ v a) :
    letI := markerOrder v
    RightAction (Multiplicative (ZMod p)) (MarkerAssignments V v) := by
  letI := markerOrder v
  exact
    { act := fun f s =>
        ⟨fun x => cycleMarkers p v h (f.val x) s.toAdd,by
          obtain ⟨x,m,hm⟩ := f.property
          rw [hm]
          exact ⟨x,⟨m.1,phaseMove p (h m.1) m.2 s.toAdd⟩,rfl⟩
      act_one := fun f => Subtype.ext (funext (fun x => cycleMarkers_zero p v h (f.val x)))
      act_mul := fun f s t => Subtype.ext (funext (fun x => cycleMarkers_add p v h (f.val x) s.toAdd t.toAdd))
      act_le_iff := by
        intro f f' s
        exact forall_congr' (fun x => cycleMarkers_le p v h (f.val x) (f'.val x) s.toAdd) }

theorem markerAssignment_free (p : ℕ) [NeZero p] (V : Type*)
    (v : Anchors A → ℕ) (h : ∀ a, p ∣ v a) :
    letI := markerOrder v
    Free (markerAssignmentAction p V v h) := by
  intro f s he
  obtain ⟨x,m,hm⟩ := f.property
  have hs := congrArg (fun f : MarkerAssignments V v => f.val x) he
  change cycleMarkers p v h (f.val x) s.toAdd = f.val x at hs
  rw [hm] at hs
  exact markerAssignment_free_on_marker p v h m s hs
where
  markerAssignment_free_on_marker (p : ℕ) [NeZero p] (v : Anchors A → ℕ)
      (h : ∀ a, p ∣ v a) (m : Σ a : Anchors A, Fin (v a))
      (s : Multiplicative (ZMod p)) (he : cycleMarkers p v h (.inr m) s.toAdd = .inr m) :
      s = 1 := congrArg Multiplicative.ofAdd (cycleMarkers_free_on_marker p v h m s.toAdd he)

theorem marker_assignments_cancel [Fintype A] [Fintype V] [DecidableLE A]
    (p : ℕ) [NeZero p] (v : Anchors A → ℕ) (h : ∀ a, p ∣ v a)
    (w : MarkerAssignments V v → ZMod p)
    (hw : ∀ f s, w ((markerAssignmentAction p V v h).act f s) = w f) :
    letI : Fintype (MarkerAssignments V v) := Fintype.ofFinite _
    ∑ f : MarkerAssignments V v, w f = 0 := by
  classical
  letI := markerOrder v
  letI : Fintype (MarkerAssignments V v) := Fintype.ofFinite _
  refine free_marker_sum_zero (markerAssignmentAction p V v h)
    (markerAssignment_free p V v h) p ?_ w hw
  simp [Fintype.card_congr Multiplicative.toAdd,ZMod.card]

end Saf.Scalar
