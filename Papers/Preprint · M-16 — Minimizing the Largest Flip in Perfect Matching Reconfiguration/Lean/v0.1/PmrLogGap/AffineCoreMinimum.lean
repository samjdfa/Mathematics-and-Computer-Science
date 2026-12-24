import PmrLogGap.PrescribedRoute
import PmrLogGap.AffinePaths

open scoped BigOperators

namespace PmrLogGap.Affine.Core

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

def incidenceLiteral (F : Incidence occ lit) (j : Fin q) (i : Fin (lit j)) : Literal (Fin v) :=
  ⟨(F.positions ⟨j,i⟩).1,F.positive ⟨j,i⟩⟩

def incidenceFormula (F : Incidence occ lit) (j : Fin q) : List (Literal (Fin v)) :=
  List.ofFn (incidenceLiteral F j)

theorem incidenceFormula_length (F : Incidence occ lit) (j : Fin q) :
    (incidenceFormula F j).length=lit j := by simp [incidenceFormula]

theorem incidence_literal_at (F : Incidence occ lit) (j : Fin q) (i : Fin (lit j)) :
    (incidenceFormula F j).get (Fin.cast (incidenceFormula_length F j).symm i) =
      incidenceLiteral F j i := by
  simp [incidenceFormula]

def literalChoices (F : Incidence occ lit) (a : (j : Fin q) → Option (Fin (lit j))) :
    ClauseChoice (incidenceFormula F) :=
  fun j => (a j).map (Fin.cast (incidenceFormula_length F j).symm)

theorem literalChoices_compatible (F : Incidence occ lit) (truth : Fin v → Bool)
    (a : (j : Fin q) → Option (Fin (lit j))) :
    Compatible (incidenceFormula F) truth (literalChoices F a) ↔
      ∀ b : Occurrence lit, a b.1=some b.2 → truth (F.positions b).1=F.positive b := by
  constructor
  · intro h b hb
    have he : literalChoices F a b.1 =
        some (Fin.cast (incidenceFormula_length F b.1).symm b.2) := by
      simp [literalChoices,hb]
    have hp := h b.1 _ he
    rw [incidence_literal_at] at hp
    exact hp
  · intro h j i hi
    cases hj : a j with
    | none => simp [literalChoices,hj] at hi
    | some k =>
      have he : Fin.cast (incidenceFormula_length F j).symm k=i := by
        simpa [literalChoices,hj] using hi
      rw [← he,incidence_literal_at]
      exact h ⟨j,k⟩ hj

theorem literalChoices_skips (F : Incidence occ lit)
    (a : (j : Fin q) → Option (Fin (lit j))) :
    skips (incidenceFormula F) (literalChoices F a) =
      ((Finset.univ : Finset (Fin q)).filter (fun j => a j=none)).card := by
  unfold skips
  congr 1
  ext j
  cases hj : a j <;> simp [literalChoices,hj]

theorem literalChoices_surjective (F : Incidence occ lit) : Function.Surjective (literalChoices F) := by
  intro a
  refine ⟨fun j => (a j).map (Fin.cast (incidenceFormula_length F j)),?_⟩
  funext j
  cases hj : a j <;> simp [literalChoices,hj]

private theorem unsatisfied_le_clause_count (F : Incidence occ lit) :
    fewestUnsatisfied (incidenceFormula F)≤q := by
  classical
  let a : Fin v → Bool := fun _ => false
  have hMin : fewestUnsatisfied (incidenceFormula F)≤unsatisfied (incidenceFormula F) a := by
    unfold fewestUnsatisfied
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  exact hMin.trans (by unfold unsatisfied; simpa using
    Finset.card_le_univ ((Finset.univ : Finset (Fin q)).filter
      (fun j => ¬ Satisfies (incidenceFormula F) a j)))

/-- The shortest terminal path whose complement has a perfect
matching has exactly the affine manuscript length. A longer path
cannot beat the all-skip upper bound, so wire avoidance is used
only in its valid length range. -/
theorem affine_core_exact_minimum (F : Incidence occ lit) (hq : 0<q) :
    let h : 0<v+q := by omega
    let d := baseline occ q+2*g*fewestUnsatisfied (incidenceFormula F)
    (∃ P : SimpleTrack (Undirected (g := g) F) d,
      P.at 0=.inr (separator ⟨0,h⟩) ∧ P.at d=.inl (separator ⟨0,h⟩) ∧
      Nonempty (CoverMatching (Undirected F) (fun x => ¬ Seen P x))) ∧
    ∀ n (P : SimpleTrack (Undirected (g := g) F) n),
      P.at 0=.inr (separator ⟨0,h⟩) → P.at n=.inl (separator ⟨0,h⟩) →
      Nonempty (CoverMatching (Undirected F) (fun x => ¬ Seen P x)) → d≤n := by
  let h : 0<v+q := by omega
  let B := baseline occ q
  let d := B+2*g*fewestUnsatisfied (incidenceFormula F)
  obtain ⟨hLower,truth,b,hCompat,hLen⟩ := affine_minimum (incidenceFormula F) B g
  constructor
  · obtain ⟨a,rfl⟩ := literalChoices_surjective F b
    have hP := prescribed_compatible_path (g := g) F h truth a
      ((literalChoices_compatible F truth a).mp hCompat)
    rw [literalChoices_skips] at hLen
    rw [← hLen]
    exact hP
  · intro n P hStart hEnd hMatching
    by_cases hShort : n≤B+2*g*q
    · have hNo := short_path_avoids_wires F hq P
        (fun a t j => by simp [hStart,separator,wirePair])
        (fun a t j => by simp [hEnd,separator,wirePair]) hShort
      have hWire (k : ℕ) (hk : k≤n) : ¬ onWire (P.at k) := by
        rintro ⟨a,t,j,he | he⟩
        · exact (hNo k hk a t j).1 he
        · exact (hNo k hk a t j).2 he
      obtain ⟨T⟩ := block_times F h P hStart hEnd hWire
      obtain ⟨C⟩ := route_choices T hWire
      obtain ⟨M⟩ := hMatching
      have hOptions := complement_matching_forces_compatibility C hWire M
      have hl := hLower C.truth (literalChoices F C.clause)
        ((literalChoices_compatible F C.truth C.clause).mpr hOptions)
      rw [literalChoices_skips,← C.exact_length] at hl
      exact hl
    · have hD : d≤B+2*g*q := Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (unsatisfied_le_clause_count F)) _
      omega

end PmrLogGap.Affine.Core
