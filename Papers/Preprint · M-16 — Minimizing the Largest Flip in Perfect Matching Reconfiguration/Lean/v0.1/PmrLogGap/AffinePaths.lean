import PmrLogGap.Ear

open scoped BigOperators

namespace PmrLogGap.Affine

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]

structure Literal (V : Type*) where
  «variable» : V
  positive : Bool

def Literal.trueUnder (a : V → Bool) (l : Literal V) : Prop := a l.«variable» = l.positive

def Satisfies (F : C → List (Literal V)) (a : V → Bool) (j : C) : Prop :=
  ∃ l ∈ F j, l.trueUnder a

noncomputable def unsatisfied (F : C → List (Literal V)) (a : V → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => ¬ Satisfies F a j)).card

abbrev ClauseChoice (F : C → List (Literal V)) := (j : C) → Option (Fin (F j).length)

def Compatible (F : C → List (Literal V)) (a : V → Bool) (p : ClauseChoice F) : Prop :=
  ∀ j i, p j = some i → ((F j).get i).trueUnder a

def skips (F : C → List (Literal V)) (p : ClauseChoice F) : ℕ :=
  (Finset.univ.filter (fun j => p j = none)).card

/-- A compatible path must skip each false clause. Conversely, all
satisfied clauses can be traversed using a true literal, so the
minimum skip count for a fixed assignment is exact. -/
theorem fixed_assignment_penalty (F : C → List (Literal V)) (a : V → Bool) :
    (∀ p, Compatible F a p → unsatisfied F a ≤ skips F p) ∧
      ∃ p, Compatible F a p ∧ skips F p = unsatisfied F a := by
  classical
  have hskip (p : ClauseChoice F) (hp : Compatible F a p) (j : C)
      (hj : ¬ Satisfies F a j) : p j = none := by
    cases h : p j with
    | none => rfl
    | some i => exact (hj ⟨(F j).get i,List.get_mem _ _,hp j i h⟩).elim
  constructor
  · intro p hp
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,hskip p hp j (Finset.mem_filter.mp hj).2⟩
  · have pick (j : C) (hj : Satisfies F a j) :
      ∃ i : Fin (F j).length, ((F j).get i).trueUnder a := by
      obtain ⟨l,hl,ht⟩ := hj
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hl
      exact ⟨i,hi.symm ▸ ht⟩
    let p : ClauseChoice F := fun j =>
      if h : Satisfies F a j then some (Classical.choose (pick j h)) else none
    have hp : Compatible F a p := by
      intro j i h
      by_cases hs : Satisfies F a j
      · have he : Classical.choose (pick j hs) = i := by simpa only [p,dif_pos hs,Option.some.injEq] using h
        exact he ▸ Classical.choose_spec (pick j hs)
      · simp [p,hs] at h
    refine ⟨p,hp,?_⟩
    unfold skips unsatisfied
    apply congrArg Finset.card
    apply Finset.ext
    intro j
    by_cases hs : Satisfies F a j <;> simp [p, hs]

noncomputable def fewestUnsatisfied (F : C → List (Literal V)) : ℕ := by
  classical
  exact (Finset.univ.image (unsatisfied F : (V → Bool) → ℕ)).min'
    ⟨unsatisfied F (fun _ => false),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩

theorem fewestUnsatisfied_attained (F : C → List (Literal V)) :
    ∃ a, unsatisfied F a=fewestUnsatisfied F := by
  classical
  let U := Finset.univ.image (unsatisfied F : (V → Bool) → ℕ)
  have hU : U.Nonempty :=
    ⟨unsatisfied F (fun _ => false), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (U.min'_mem hU)
  exact ⟨a, ha⟩

theorem fewestUnsatisfied_le (F : C → List (Literal V)) (a : V → Bool) :
    fewestUnsatisfied F≤unsatisfied F a := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)

/-- Minimizing over the variable path and then the clause options gives
the exact affine length d+2*g*u(F), with clauses counted by occurrence. -/
theorem affine_minimum (F : C → List (Literal V)) (d g : ℕ) :
    (∀ a p, Compatible F a p → d+2*g*fewestUnsatisfied F ≤ d+2*g*skips F p) ∧
      ∃ a p, Compatible F a p ∧ d+2*g*skips F p = d+2*g*fewestUnsatisfied F := by
  classical
  let U := Finset.univ.image (unsatisfied F : (V → Bool) → ℕ)
  have hU : U.Nonempty := ⟨_,Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _,rfl⟩⟩
  constructor
  · intro a p hp
    have hu : fewestUnsatisfied F ≤ unsatisfied F a :=
      U.min'_le _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hu.trans ((fixed_assignment_penalty F a).1 p hp))) _
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (U.min'_mem hU)
    obtain ⟨p,hp,h⟩ := (fixed_assignment_penalty F a).2
    exact ⟨a,p,hp,by rw [h]; congr 2⟩

section Occurrence

/-- In the complement of the path each marked variable or literal
pair is either wholly present or wholly absent. The private pair is
always present. Odd connections are represented by their end-edge
choices. -/
def Present (survive : Finset Bool) := {x : Option Bool // ∀ i, x = some i → i ∈ survive}

def Allowed (x y : Option Bool) : Prop :=
  (∃ i, x = some i ∧ y = some i) ∨ (x = none ∧ y ≠ none) ∨ (x ≠ none ∧ y = none)

/-- A private pair is matchable precisely when at least one of its
two marked pairs survives. If both survive, use an internal pair
edge for the pair not assigned to the private vertices. -/
theorem occurrence_matchable (survive : Finset Bool) :
    (∃ M : Present survive ≃ Present survive, ∀ x, Allowed x.val (M x).val) ↔ survive.Nonempty := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    let a : Present survive := ⟨none, by simp⟩
    have hn : (M a).val ≠ none := by
      simpa [Allowed, a] using hM a
    cases hb : (M a).val with
    | none => exact (hn hb).elim
    | some i => exact ⟨i, (M a).property i hb⟩
  · rintro ⟨i, hi⟩
    let a : Present survive := ⟨none, by simp⟩
    let b : Present survive := ⟨some i, by
      intro j hj
      exact Option.some.inj hj ▸ hi⟩
    have hab : a ≠ b := by
      intro h
      have hval : (none : Option Bool) = some i :=
        congrArg (fun x : Present survive => x.val) h
      cases hval
    have hba : b ≠ a := Ne.symm hab
    let f : Present survive → Present survive :=
      fun x => if x = a then b else if x = b then a else x
    have hfa : f a = b := by simp [f]
    have hfb : f b = a := by simp [f, hba]
    have hfix (x : Present survive) (hxa : x ≠ a) (hxb : x ≠ b) :
        f x = x := by
      simp [f, hxa, hxb]
    have hinv (x : Present survive) : f (f x) = x := by
      by_cases hxa : x = a
      · rw [hxa, hfa, hfb]
      · by_cases hxb : x = b
        · rw [hxb, hfb, hfa]
        · calc
            f (f x) = f x := congrArg f (hfix x hxa hxb)
            _ = x := hfix x hxa hxb
    refine ⟨{ toFun := f, invFun := f, left_inv := hinv, right_inv := hinv }, ?_⟩
    intro x
    change Allowed x.val (f x).val
    by_cases hxa : x = a
    · rw [hxa, hfa]
      simp [Allowed, a, b]
    · by_cases hxb : x = b
      · rw [hxb, hfb]
        simp [Allowed, a, b]
      · rw [hfix x hxa hxb]
        cases he : x.val with
        | none => exact (hxa (Subtype.ext he)).elim
        | some j => exact Or.inl ⟨j, by simp [he], by simp [he]⟩

end Occurrence

end PmrLogGap.Affine
