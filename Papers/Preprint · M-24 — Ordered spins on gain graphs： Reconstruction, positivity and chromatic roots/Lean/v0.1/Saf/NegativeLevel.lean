import Saf.Reciprocity

open scoped BigOperators
open Polynomial

namespace Saf

variable {V E G Q : Type*} [Group G] [PartialOrder Q] [Fintype V]

noncomputable def levelPolynomial (D : GainDigraph V E G) (S : Set E) : ℚ[X] :=
  OrderPolynomial.polynomial (P := LevelQuotient D S) false

theorem levelPolynomial_nat (D : GainDigraph V E G) (S : Set E) (q : ℕ) :
    (levelPolynomial D S).eval (q:ℚ) = (levelCount D S q : ℚ) := by
  rw [levelPolynomial,OrderPolynomial.eval_nat]
  unfold OrderPolynomial.mapCount levelCount
  congr 1
  exact Nat.card_congr
    { toFun := fun f => ⟨f.val,f.property⟩
      invFun := fun f => ⟨f,f.monotone⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => OrderHom.ext (fun _ => rfl) }

theorem levelPolynomial_one (D : GainDigraph V E G) (S : Set E) :
    (levelPolynomial D S).eval 1 = 1 := by
  letI : Unique (LevelQuotient D S →o Fin 1) :=
    ⟨⟨fun _ => 0,fun _ _ _ => le_rfl⟩,fun f => OrderHom.ext (fun _ => Subsingleton.elim _ _)⟩
  simpa [levelCount] using levelPolynomial_nat D S 1

/-- The actual polynomial evaluation in the negative-level cut lemma. -/
theorem levelPolynomial_neg_one [Nonempty V] (D : GainDigraph V E G)
    (S : Set E) (hcon : Connected D) :
    (levelPolynomial D S).eval (-1) = if Dijoin D S then -1 else 0 := by
  classical
  rw [levelPolynomial,OrderPolynomial.reciprocity,OrderPolynomial.eval_nat]
  have h := signed_strict_one_dijoin D S hcon
  unfold signedStrictOne at h
  by_cases hd : Dijoin D S
  · simp only [hd,if_pos] at h ⊢
    exact_mod_cast h
  · simp only [hd,if_neg] at h ⊢
    exact_mod_cast h

variable [Fintype E] [Fintype Q]

noncomputable def successOn (A : RightAction G Q) (D : GainDigraph V E G)
    (f : V → Q) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => A.act (f (D.tail e)) (D.gain e) ≤ f (D.head e))

theorem one_position_count [LinearOrder E] (A : RightAction G Q)
    (D : GainDigraph V E G) (J : Finset E) :
    spinCount A D (↑J) 1 = (successfulSubsets (successOn A D) J).card := by
  classical
  let e := onePositionIso A
  have ht (f : V → Layer Q 1) :
      BaseTests (layeredAction A 1) D (↑J) f ↔
        BaseTests A D (↑J) (fun x => e.equiv (f x)) := by
    constructor <;> intro h a ha
    · rw [← e.action]
      exact (e.order _ _).mpr (h a ha)
    · apply (e.order _ _).mp
      rw [e.action]
      exact h a ha
  let eqv : {f : V → Layer Q 1 // BaseTests (layeredAction A 1) D (↑J) f} ≃
      {f : V → Q // BaseTests A D (↑J) f} :=
    { toFun := fun f => ⟨fun x => e.equiv (f.val x),(ht f.val).mp f.property⟩
      invFun := fun f => ⟨fun x => e.equiv.symm (f.val x),(ht _).mpr (by simpa using f.property)⟩
      left_inv := fun f => Subtype.ext (funext (fun x => e.equiv.symm_apply_apply _))
      right_inv := fun f => Subtype.ext (funext (fun x => e.equiv.apply_symm_apply _)) }
  let e' : {f : V → Q // BaseTests A D (↑J) f} ≃ successfulSubsets (successOn A D) J :=
    Equiv.subtypeEquivRight (fun f => by
      simp [successfulSubsets,successOn,BaseTests,Finset.subset_iff])
  rw [spinCount,Nat.card_congr ((liftMapEquiv _ _ _).trans (eqv.trans e')),
    Nat.card_eq_fintype_card,Fintype.card_coe]

variable [LinearOrder E] [DecidableLE Q]

/-- The subset polynomial continues the ordinary avoidance count in
the outer level variable at any rational copy parameter. -/
noncomputable def avoidanceLevels (A : RightAction G Q) (D : GainDigraph V E G) (copies : ℚ) : ℚ[X] :=
  ∑ J ∈ (Finset.univ : Finset E).powerset,
    C ((-1 : ℚ)^J.card * copies^componentsCard D J *
      ((successfulSubsets (successOn A D) J).card : ℚ)) * levelPolynomial D (↑J)

theorem avoidanceLevels_nat (A : RightAction G Q) (D : GainDigraph V E G) (q k : ℕ) :
    (avoidanceLevels A D (k:ℚ)).eval (q:ℚ) = refined A D false q k 1 (0:ℚ) 1 := by
  rw [subset_expansion]
  simp only [avoidanceLevels,eval_finset_sum,eval_mul,eval_C,levelPolynomial_nat,zero_sub]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [selected_count_factor,one_position_count]
  push_cast
  change _ = (-1:ℚ)^J.card *
    ((levelCount D (↑J) q : ℚ)*(k:ℚ)^componentsCard D J*
      ((successfulSubsets (successOn A D) J).card : ℚ))
  ring

theorem avoidanceLevels_neg_one [Nonempty V] (A : RightAction G Q) (D : GainDigraph V E G)
    (hD : Connected D) (k : ℚ) :
    (avoidanceLevels A D k).eval (-1) =
      -∑ J ∈ (Finset.univ : Finset E).powerset.filter (fun J => Dijoin D (↑J)),
        (-1 : ℚ)^J.card * k^componentsCard D J *
          ((successfulSubsets (successOn A D) J).card : ℚ) := by
  classical
  simp only [avoidanceLevels,eval_finset_sum,eval_mul,eval_C,levelPolynomial_neg_one D _ hD]
  rw [← Finset.sum_neg_distrib,Finset.sum_filter]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  by_cases h : Dijoin D (↑J) <;> simp [h]

section Table

universe u
variable {V W E F G : Type u} [Group G] [Fintype G]
  [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

noncomputable def jointLevelPolynomial (D : RankedDigraph V E G) (D' : RankedDigraph W F G)
    (i : Joint D D') : ℚ[X] :=
  i.elim (fun B => levelPolynomial D.digraph (↑B.val))
    (fun C => -levelPolynomial D'.digraph (↑C.val))

/-- The forward table recovery holds coefficientwise in the level
polynomials, and therefore at each negative level as well. -/
theorem recover_level_polynomials (D : RankedDigraph V E G) (D' : RankedDigraph W F G)
    (hs : ∀ e f, D.digraph.tail e = D.digraph.tail f → D.digraph.head e = D.digraph.head f → e = f)
    (hs' : ∀ e f, D'.digraph.tail e = D'.digraph.tail f → D'.digraph.head e = D'.digraph.head f → e = f)
    (N : ℕ) (hV : Fintype.card V ≤ N) (hW : Fintype.card W ≤ N)
    (htest : ∀ ℓ : ℕ, 0 < ℓ → ∀ (T : Type u) [Fintype T] [PartialOrder T] [DecidableLE T]
      (A : RightAction G T), Free A → Nat.card (Orbits A) ≤ N →
      ∀ t : ℚ, refined A D.digraph false ℓ 1 1 t 1 = refined A D'.digraph false ℓ 1 1 t 1) :
    ∀ (s : Types (jointType D D') (jointAction D D')) (j : ℕ),
      ∑ i ∈ Finset.univ.filter (fun i =>
        Quotient.mk (typeSetoid (jointType D D') (jointAction D D')) i = s ∧
          jointOmissions D D' i = j), jointLevelPolynomial D D' i = 0 := by
  classical
  intro s j
  apply OrderPolynomial.continuation
  intro q hq
  rw [eval_finset_sum,eval_zero]
  have he (i : Joint D D') :
      (jointLevelPolynomial D D' i).eval (q:ℚ) = jointWeight D D' q i := by
    cases i <;> simp [jointLevelPolynomial,jointWeight,levelPolynomial_nat]
  simp_rw [he]
  exact recover_table_values D D' hs hs' N q hV hW (htest q hq) s j

end Table
end Saf
