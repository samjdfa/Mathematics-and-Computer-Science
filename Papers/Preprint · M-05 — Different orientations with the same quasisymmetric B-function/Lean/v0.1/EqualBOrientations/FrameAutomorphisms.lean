import EqualBOrientations.StubConnectivity

namespace EqualBOrientations

open Finset
open scoped BigOperators

abbrev FrameVertex := FrameSource ⊕ FrameSink

def frameGraphAdj : FrameVertex → FrameVertex → Bool
  | .inl s,.inr t | .inr t,.inl s => frameArc s t
  | _,_ => false

def frameDegree (x : FrameVertex) : ℕ :=
  ∑ y : FrameVertex, if frameGraphAdj x y then 1 else 0

def frameXNeighbors (x : FrameVertex) : ℕ :=
  ∑ y : FrameVertex, if frameGraphAdj x y ∧ frameDegree y = 3 then 1 else 0

def frameRoot (i : Fin 4) : FrameVertex := .inl (.inl i)
def frameAux (i : Fin 3) : FrameVertex := .inl (.inr i)
def framePair (i : FrameSink) : FrameVertex := .inr i

def frameMap (r : Fin 4 → Fin 4) : FrameVertex → FrameVertex :=
  Sum.map (frameSourceMap r) (frameSinkMap r)

def rootInversions (r : Fin 4 → Fin 4) : ℕ :=
  ((univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2 ∧ r p.2 < r p.1).card

def EvenRootPermutation (r : Fin 4 → Fin 4) : Prop :=
  Function.Bijective r ∧ rootInversions r % 2 = 0

def FrameAutomorphism (e : Equiv.Perm FrameVertex) : Prop :=
  ∀ x y, frameGraphAdj (e x) (e y) = frameGraphAdj x y

private theorem root_recovery :
    ∀ x : FrameVertex, frameDegree x = 6 → frameXNeighbors x = 3 →
      ∃ i : Fin 4, x = frameRoot i := by decide

private theorem auxiliary_recovery :
    ∀ x : FrameVertex, frameDegree x = 6 → frameXNeighbors x = 2 →
      ∃ i : Fin 3, x = frameAux i := by decide

private theorem root_degree : ∀ i : Fin 4,
    frameDegree (frameRoot i) = 6 ∧ frameXNeighbors (frameRoot i) = 3 := by decide

private theorem aux_degree : ∀ i : Fin 3,
    frameDegree (frameAux i) = 6 ∧ frameXNeighbors (frameAux i) = 2 := by decide

private theorem preserve_frameDegree (e : Equiv.Perm FrameVertex)
    (he : FrameAutomorphism e) (x : FrameVertex) : frameDegree (e x) = frameDegree x := by
  unfold frameDegree
  apply Fintype.sum_equiv e.symm
  intro y
  rw [← he x (e.symm y), e.apply_symm_apply]

private theorem preserve_frameXNeighbors (e : Equiv.Perm FrameVertex)
    (he : FrameAutomorphism e) (x : FrameVertex) :
    frameXNeighbors (e x) = frameXNeighbors x := by
  unfold frameXNeighbors
  apply Fintype.sum_equiv e.symm
  intro y
  rw [← he x (e.symm y), e.apply_symm_apply, ← preserve_frameDegree e he (e.symm y),
    e.apply_symm_apply]

/-- A pair sink is determined by its sink class and its two root
neighbors. -/
private theorem frame_pair_recovery :
    ∀ (r : Fin 4 → Fin 4), (∀ i j, r i = r j → i = j) →
    ∀ (p : FrameSink) (v : FrameVertex),
      frameDegree v = frameDegree (framePair p) →
      (∀ i, frameGraphAdj v (frameRoot (r i)) = frameGraphAdj (framePair p) (frameRoot i)) →
      v = frameMap r (framePair p) := by decide

/-- The auxiliary source for matching i is determined by its X
neighborhood, so any root-induced permutation extends in at most
one way. -/
private theorem frame_aux_recovery :
    ∀ (r : Fin 4 → Fin 4), (∀ i j, r i = r j → i = j) →
    ∀ (i j : Fin 3),
      (∀ p : Fin 6,
        frameGraphAdj (frameAux j) (frameMap r (framePair (.inl p))) =
          frameGraphAdj (frameAux i) (framePair (.inl p))) →
      frameAux j = frameMap r (frameAux i) := by decide

/-- Unique local action of a permutation on pairs and matchings.
The 24 root permutations give the same parity on the three
matchings. A cyclic matching permutation is exactly the condition
for preserving the Y incidences. -/
theorem matching_cycle_iff_even :
    ∀ (r : Fin 4 → Fin 4), (∀ i j, r i = r j → i = j) →
      ((∀ i : Fin 3, matchingMap r (i+1) = matchingMap r i+1) ↔
        rootInversions r % 2 = 0) := by decide

private theorem frame_incidence_iff_cycle :
    ∀ (r : Fin 4 → Fin 4), (∀ i j, r i = r j → i = j) →
      ((∀ x y, frameGraphAdj (frameMap r x) (frameMap r y) = frameGraphAdj x y) ↔
        ∀ i : Fin 3, matchingMap r (i+1) = matchingMap r i+1) := by decide

private theorem frame_map_injective :
    ∀ (r : Fin 4 → Fin 4), (∀ i j, r i = r j → i = j) →
      ∀ x y : FrameVertex, frameMap r x = frameMap r y → x = y := by decide

/-- Restricting to the roots is injective on frame automorphisms, and
its image consists exactly of the even permutations of the four roots. -/
theorem frame_automorphism_restriction (e : Equiv.Perm FrameVertex) (he : FrameAutomorphism e) :
    ∃! r : Fin 4 → Fin 4, EvenRootPermutation r ∧ ∀ x, e x = frameMap r x := by
  classical
  have hroot (i : Fin 4) : ∃ j, e (frameRoot i) = frameRoot j := by
    apply root_recovery
    · rw [preserve_frameDegree e he]
      exact (root_degree i).1
    · rw [preserve_frameXNeighbors e he]
      exact (root_degree i).2
  choose r hr using hroot
  have hinj : Function.Injective r := by
    intro i j h
    have e := e.injective ((hr i).trans ((congrArg frameRoot h).trans (hr j).symm))
    exact Sum.inl.inj (Sum.inl.inj e)
  have hp (p : FrameSink) : e (framePair p) = frameMap r (framePair p) := by
    apply frame_pair_recovery r (fun _ _ => hinj)
    · exact preserve_frameDegree e he _
    · intro i
      rw [← hr i,he]
  have ha (i : Fin 3) : e (frameAux i) = frameMap r (frameAux i) := by
    obtain ⟨j,hj⟩ := auxiliary_recovery (e (frameAux i))
      ((preserve_frameDegree e he _).trans (aux_degree i).1)
      ((preserve_frameXNeighbors e he _).trans (aux_degree i).2)
    rw [hj]
    apply frame_aux_recovery r (fun _ _ => hinj)
    intro p
    rw [← hj,← hp,he]
  have hall (x : FrameVertex) : e x = frameMap r x := by
    rcases x with (i | i) | p
    · exact hr i
    · exact ha i
    · exact hp p
  have hc := (frame_incidence_iff_cycle r (fun _ _ => hinj)).mp (by
    intro x y
    rw [← hall x,← hall y,he])
  refine ⟨r,⟨Finite.bijective_of_injective hinj,(matching_cycle_iff_even r (fun _ _ => hinj)).mp hc⟩,
    hall,?_⟩
  intro s hs
  funext i
  have h := (hs.2 (frameRoot i)).symm.trans (hr i)
  exact Sum.inl.inj (Sum.inl.inj h)

theorem even_root_extends (r : Fin 4 → Fin 4) (hr : EvenRootPermutation r) :
    ∃! e : Equiv.Perm FrameVertex, FrameAutomorphism e ∧ ∀ i, e (frameRoot i) = frameRoot (r i) := by
  let e := Equiv.ofBijective (frameMap r) (Finite.bijective_of_injective
    (frame_map_injective r (fun _ _ => hr.1.injective)))
  have hc := (matching_cycle_iff_even r (fun _ _ => hr.1.injective)).mpr hr.2
  have he : FrameAutomorphism e := (frame_incidence_iff_cycle r (fun _ _ => hr.1.injective)).mpr hc
  refine ⟨e,⟨he,fun _ => rfl⟩,?_⟩
  intro f hf
  obtain ⟨s,hs,_⟩ := frame_automorphism_restriction f hf.1
  have hsr : s = r := by
    funext i
    exact Sum.inl.inj (Sum.inl.inj ((hs.2 (frameRoot i)).symm.trans (hf.2 i)))
  ext x
  simpa [e,hsr] using hs.2 x

def frameAutomorphismGroup : Subgroup (Equiv.Perm FrameVertex) where
  carrier := {e | FrameAutomorphism e}
  one_mem' _ _ := rfl
  mul_mem' ha hb x y := (ha _ _).trans (hb x y)
  inv_mem' := by
    intro e he x y
    have h := he (e.symm x) (e.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- The restriction acts on roots with their group composition. Its
preimage of a root permutation is unique by the incidence proof. -/
noncomputable def restrictFrameRoots :
    frameAutomorphismGroup →* Equiv.Perm (Fin 4) where
  toFun e := by
    let r := Classical.choose (frame_automorphism_restriction e.val e.property).exists
    have hr : EvenRootPermutation r := (Classical.choose_spec
      (frame_automorphism_restriction e.val e.property).exists).1
    exact Equiv.ofBijective r hr.1
  map_one' := by
    ext i
    have h := (Classical.choose_spec
      (frame_automorphism_restriction (1 : Equiv.Perm FrameVertex) frameAutomorphismGroup.one_mem).exists).2
    exact Sum.inl.inj (Sum.inl.inj (h (frameRoot i)).symm)
  map_mul' a b := by
    ext i
    let r (e : frameAutomorphismGroup) :=
      Classical.choose (frame_automorphism_restriction e.val e.property).exists
    have h (e : frameAutomorphismGroup) (j : Fin 4) : e.val (frameRoot j) = frameRoot (r e j) :=
      (Classical.choose_spec (frame_automorphism_restriction e.val e.property).exists).2 (frameRoot j)
    change r (a*b) i = r a (r b i)
    have hh := h (a*b) i
    change a.val (b.val (frameRoot i)) = frameRoot (r (a*b) i) at hh
    rw [h b i,h a (r b i)] at hh
    exact Sum.inl.inj (Sum.inl.inj hh.symm)

theorem restrictFrameRoots_injective : Function.Injective restrictFrameRoots := by
  intro a b h
  let r (e : frameAutomorphismGroup) :=
    Classical.choose (frame_automorphism_restriction e.val e.property).exists
  have he : r a = r b := by
    funext i
    exact congrArg (fun e : Equiv.Perm (Fin 4) => e i) h
  apply Subtype.ext
  ext x
  have ha := (Classical.choose_spec (frame_automorphism_restriction a.val a.property).exists).2 x
  have hb := (Classical.choose_spec (frame_automorphism_restriction b.val b.property).exists).2 x
  exact ha.trans ((congrArg (fun r => frameMap r x) he).trans hb.symm)

theorem restrictFrameRoots_range (r : Equiv.Perm (Fin 4)) :
    r ∈ restrictFrameRoots.range ↔ rootInversions r % 2 = 0 := by
  constructor
  · rintro ⟨e,rfl⟩
    exact (Classical.choose_spec
      (frame_automorphism_restriction e.val e.property).exists).1.2
  · intro hr
    obtain ⟨e,he,_⟩ := even_root_extends r ⟨r.bijective,hr⟩
    let E : frameAutomorphismGroup := ⟨e,he.1⟩
    refine ⟨E,?_⟩
    ext i
    have hh := (Classical.choose_spec (frame_automorphism_restriction e he.1).exists).2 (frameRoot i)
    exact Sum.inl.inj (Sum.inl.inj (hh.symm.trans (he.2 i)))

/-- The frame automorphism group is identified with the subgroup
of even permutations of four letters by restriction to the roots. -/
noncomputable def frameAlternatingEquiv :
    frameAutomorphismGroup ≃* restrictFrameRoots.range :=
  MulEquiv.ofBijective restrictFrameRoots.rangeRestrict
    ⟨fun _ _ h => restrictFrameRoots_injective (congrArg Subtype.val h),
      by rintro ⟨r,e,rfl⟩; exact ⟨e,rfl⟩⟩

end EqualBOrientations
