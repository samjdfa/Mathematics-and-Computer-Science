import Saf.LeadingDijoin

open scoped BigOperators
open Polynomial

namespace Saf

variable {V E G Q : Type*} [Group G] [PartialOrder Q]

structure PositionOrder (D : GainDigraph V E G) (J : Set E) where
  vertex : V

def selectedReach {D : GainDigraph V E G} {J : Set E} (a b : PositionOrder D J) :=
  Relation.ReflTransGen (selectedEdge D J) a.vertex b.vertex

private theorem reach_rank {D : GainDigraph V E G} {J : Set E}
    (rank : V → ℕ) (hr : ∀ e, rank (D.tail e) < rank (D.head e))
    {x y : V} (h : Relation.ReflTransGen (selectedEdge D J) x y) :
    x = y ∨ rank x < rank y := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ he ih =>
    obtain ⟨e,_,rfl,rfl⟩ := he
    rcases ih with rfl | hi
    · exact Or.inr (hr e)
    · exact Or.inr (hi.trans (hr e))

def positionOrder (D : RankedDigraph V E G) (J : Set E) : PartialOrder (PositionOrder D.digraph J) where
  le := selectedReach
  le_refl _ := .refl
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm x y h h' := by
    rcases reach_rank D.rank D.increases h with he | hl
    · cases x; cases y; congr
    · rcases reach_rank D.rank D.increases h' with he | hl'
      · cases x; cases y; congr
      · exact (hl.not_ge hl'.le).elim

instance [Fintype V] (D : GainDigraph V E G) (J : Set E) : Fintype (PositionOrder D J) :=
  Fintype.ofEquiv V ⟨PositionOrder.mk,PositionOrder.vertex,fun _ => rfl,by intro a; cases a; rfl⟩

theorem position_card [Fintype V] (D : GainDigraph V E G) (J : Set E) :
    Fintype.card (PositionOrder D J) = Fintype.card V :=
  Fintype.card_congr ⟨PositionOrder.vertex,PositionOrder.mk,by intro a; cases a; rfl,fun _ => rfl⟩

def PosCompare {m : ℕ} (strict : Bool) (a b : Fin m) : Prop :=
  if strict then a < b else a ≤ b

private theorem position_choice_iff (D : RankedDigraph V E G) (J : Set E)
    (strict : Bool) {m : ℕ} (u : V → Fin m) :
    letI := positionOrder D J
    (∀ e ∈ J, PosCompare strict (u (D.digraph.tail e)) (u (D.digraph.head e))) ↔
      OrderPolynomial.Ordered strict (fun x : PositionOrder D.digraph J => u x.vertex) := by
  letI := positionOrder D J
  have hEdge (e : E) (he : e ∈ J) :
      (PositionOrder.mk (D.digraph.tail e) : PositionOrder D.digraph J) <
        PositionOrder.mk (D.digraph.head e) := by
    apply lt_of_le_of_ne
    · exact .single ⟨e,he,rfl,rfl⟩
    · intro h
      have heq := congrArg PositionOrder.vertex h
      exact (D.increases e).ne (congrArg D.rank heq)
  cases strict
  · constructor
    · intro h x y hxy
      change Relation.ReflTransGen (selectedEdge D.digraph J) x.vertex y.vertex at hxy
      induction hxy with
      | refl => exact le_rfl
      | tail _ he ih =>
        obtain ⟨e,he,rfl,rfl⟩ := he
        exact ih.trans (h e he)
    · intro h e he
      exact h (hEdge e he).le
  · constructor
    · intro h x y hxy
      have hreach : Relation.ReflTransGen (selectedEdge D.digraph J) x.vertex y.vertex := hxy.le
      have step {x y : V} (p : Relation.ReflTransGen (selectedEdge D.digraph J) x y) :
          x = y ∨ u x < u y := by
        induction p with
        | refl => exact Or.inl rfl
        | tail _ hEdge ih =>
          obtain ⟨e,he,rfl,rfl⟩ := hEdge
          rcases ih with rfl | hl
          · exact Or.inr (h e he)
          · exact Or.inr (hl.trans (h e he))
      rcases step hreach with he | hl
      · exact (hxy.ne (by cases x; cases y; congr)).elim
      · exact hl
    · intro h e he
      exact h (hEdge e he)

noncomputable def positionPolynomial [Fintype V] (D : RankedDigraph V E G)
    (J : Set E) (strict : Bool) : ℚ[X] :=
  letI := positionOrder D J
  OrderPolynomial.polynomial (P := PositionOrder D.digraph J) strict

theorem positionPolynomial_eval [Fintype V] (D : RankedDigraph V E G)
    (J : Set E) (strict : Bool) (m : ℕ) :
    (positionPolynomial D J strict).eval (m:ℚ) =
      (Nat.card {f : V → Fin m // ∀ e ∈ J,
        PosCompare strict (f (D.digraph.tail e)) (f (D.digraph.head e))} : ℚ) := by
  letI := positionOrder D J
  rw [positionPolynomial,OrderPolynomial.eval_nat,OrderPolynomial.mapCount]
  congr 1
  apply Nat.card_congr
  exact
    { toFun := fun f => ⟨fun x => f.val (PositionOrder.mk x),
        (position_choice_iff D J strict _).mpr (by simpa using f.property)⟩
      invFun := fun f => ⟨fun x => f.val x.vertex,(position_choice_iff D J strict _).mp f.property⟩
      left_inv := fun f => Subtype.ext (funext (fun x => by cases x; rfl))
      right_inv := fun _ => rfl }

variable [Fintype V] [Fintype E] [Fintype Q] [DecidableLE Q]

abbrev BaseColor (Q : Type*) (ℓ k : ℕ) := Fin ℓ × Fin k × Q

def assemble {ℓ k m : ℕ} (b : V → BaseColor Q ℓ k) (p : V → Fin m) :
    V → Label Q ℓ k m := fun x => ((b x).1,(b x).2.1,(b x).2.2,p x)

def basePositionEquiv (ℓ k m : ℕ) : ((V → BaseColor Q ℓ k) × (V → Fin m)) ≃
    (V → Label Q ℓ k m) where
  toFun f := assemble f.1 f.2
  invFun f := (fun v => ((f v).level,(f v).copy,(f v).spin),fun v => (f v).position)
  left_inv _ := rfl
  right_inv _ := rfl

def PositionTied {ℓ k : ℕ} (D : GainDigraph V E G) (b : V → BaseColor Q ℓ k)
    (e : E) : Prop :=
  (b (D.tail e)).1 = (b (D.head e)).1 ∧ (b (D.tail e)).2.1 = (b (D.head e)).2.1

def leftSpin {ℓ k : ℕ} (A : RightAction G Q) (D : GainDigraph V E G)
    (b : V → BaseColor Q ℓ k) (e : E) := A.act (b (D.tail e)).2.2 (D.gain e)

def rightSpin {ℓ k : ℕ} (D : GainDigraph V E G) (b : V → BaseColor Q ℓ k) (e : E) :=
  (b (D.head e)).2.2

noncomputable def fixedSuccess {ℓ k : ℕ} (A : RightAction G Q)
    (D : GainDigraph V E G) (b : V → BaseColor Q ℓ k) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => PositionTied D b e ∧ leftSpin A D b e < rightSpin D b e)

noncomputable def variableSuccess {ℓ k : ℕ} (A : RightAction G Q)
    (D : GainDigraph V E G) (b : V → BaseColor Q ℓ k) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => PositionTied D b e ∧ leftSpin A D b e = rightSpin D b e)

noncomputable def acceptedPositions {ℓ k m : ℕ} (A : RightAction G Q)
    (D : GainDigraph V E G) (b : V → BaseColor Q ℓ k) (p : V → Fin m) (strict : Bool) : Finset E := by
  classical
  exact (variableSuccess A D b).filter (fun e => PosCompare strict (p (D.tail e)) (p (D.head e)))

private theorem self_interval (q : Q) : intervalSize q q = 1 := by
  letI : Unique {r : Q // q ≤ r ∧ r ≤ q} :=
    ⟨⟨q,le_rfl,le_rfl⟩,fun r => Subtype.ext (le_antisymm r.property.2 r.property.1)⟩
  exact Fintype.card_unique

noncomputable def fixedWeight {ℓ k : ℕ} (A : RightAction G Q)
    (D : GainDigraph V E G) (b : V → BaseColor Q ℓ k) (t u : ℚ) :=
  t^(fixedSuccess A D b).card *
    u^(∑ e ∈ fixedSuccess A D b, intervalSize (leftSpin A D b e) (rightSpin D b e))

theorem success_factor {ℓ k m : ℕ} (A : RightAction G Q) (D : GainDigraph V E G)
    (b : V → BaseColor Q ℓ k) (p : V → Fin m) (strict : Bool) (t u : ℚ) :
    t^(successes A D strict (assemble b p)).card *
      u^(∑ e ∈ successes A D strict (assemble b p), arcInterval A D (assemble b p) e) =
      fixedWeight A D b t u * (t*u)^(acceptedPositions A D b p strict).card := by
  classical
  have he : successes A D strict (assemble b p) =
      fixedSuccess A D b ∪ acceptedPositions A D b p strict := by
    ext e
    simp only [successes,fixedSuccess,acceptedPositions,variableSuccess,Finset.mem_filter,
      Finset.mem_univ,true_and,Finset.mem_union]
    change (_ ∧ _ ∧ (_ ∨ (_ ∧ _))) ↔ (_ ∧ _) ∨ ((_ ∧ _) ∧ _)
    dsimp [PositionTied,leftSpin,rightSpin,assemble,Label.level,Label.copy,Label.spin,Label.position,
      PosCompare,successful,positionTest]
    tauto
  have hd : Disjoint (fixedSuccess A D b) (acceptedPositions A D b p strict) :=
    Finset.disjoint_left.mpr (fun e h₁ h₂ =>
      ((Finset.mem_filter.mp h₁).2.2).ne ((Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.2))
  have hi : (∑ e ∈ acceptedPositions A D b p strict, arcInterval A D (assemble b p) e) =
      (acceptedPositions A D b p strict).card := by
    trans ∑ _e ∈ acceptedPositions A D b p strict, (1 : ℕ)
    · refine Finset.sum_congr rfl (fun e he => ?_)
      have hEq := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2
      change intervalSize (leftSpin A D b e) (rightSpin D b e) = 1
      rw [hEq,self_interval]
    · simp
  rw [he,Finset.card_union_of_disjoint hd,Finset.sum_union hd,hi,pow_add,pow_add,mul_pow]
  unfold fixedWeight
  change t^_ * t^_ * (u^_ * u^_) = (t^_ * u^_) * (t^_ * u^_)
  ring

/-- Polynomial continuation of the position parameter, including the
interval weight. Equal transported base spins contribute singleton
intervals, hence the subset weight t*u−1. -/
noncomputable def refinedPositions (A : RightAction G Q) (D : RankedDigraph V E G)
    (strict : Bool) (ℓ k : ℕ) (t u : ℚ) : ℚ[X] := by
  classical
  exact ∑ b : V → BaseColor Q ℓ k,
    if ∀ e, (b (D.digraph.tail e)).1 ≤ (b (D.digraph.head e)).1 then
      C (fixedWeight A D.digraph b t u) *
        ∑ J ∈ (variableSuccess A D.digraph b).powerset,
          C ((t*u-1)^J.card) * positionPolynomial D (↑J) strict
    else 0

private theorem selected_position_count {ℓ k m : ℕ} (A : RightAction G Q)
    (D : RankedDigraph V E G) (b : V → BaseColor Q ℓ k) (strict : Bool)
    (J : Finset E) (hJ : J ⊆ variableSuccess A D.digraph b) :
    (positionPolynomial D (↑J) strict).eval (m:ℚ) =
      ∑ p : V → Fin m, if J ⊆ acceptedPositions A D.digraph b p strict then (1:ℚ) else 0 := by
  classical
  rw [positionPolynomial_eval,← Finset.sum_filter]
  let C := Finset.univ.filter (fun p : V → Fin m => J ⊆ acceptedPositions A D.digraph b p strict)
  let e : {f : V → Fin m // ∀ a ∈ (↑J : Set E),
      PosCompare strict (f (D.digraph.tail a)) (f (D.digraph.head a))} ≃ C :=
    Equiv.subtypeEquivRight (by
      intro p
      simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨fun h a ha => Finset.mem_filter.mpr ⟨hJ ha,h a ha⟩,fun h a ha =>
        (Finset.mem_filter.mp (h ha)).2⟩)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  simp [C]

theorem refinedPositions_nat (A : RightAction G Q) (D : RankedDigraph V E G)
    (strict : Bool) (ℓ k m : ℕ) (t u : ℚ) :
    (refinedPositions A D strict ℓ k t u).eval (m:ℚ) =
      refined A D.digraph strict ℓ k m t u := by
  classical
  unfold refined
  rw [← Fintype.sum_equiv (basePositionEquiv ℓ k m) _ _ (fun _ => rfl),Fintype.sum_prod_type]
  simp only [refinedPositions,eval_finset_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases h : ∀ e, (b (D.digraph.tail e)).1 ≤ (b (D.digraph.head e)).1
  · simp only [h,if_true,eval_mul,eval_C,eval_finset_sum,basePositionEquiv,Equiv.coe_fn_mk,
      assemble,Label.level]
    have L : ∀ p : V → Fin m,
        t^(successes A D.digraph strict (assemble b p)).card *
          u^(∑ e ∈ successes A D.digraph strict (assemble b p), arcInterval A D.digraph (assemble b p) e) =
          fixedWeight A D.digraph b t u * (t*u)^(acceptedPositions A D.digraph b p strict).card :=
      fun p => success_factor A D.digraph b p strict t u
    change fixedWeight A D.digraph b t u * _ =
      ∑ p : V → Fin m, t^(successes A D.digraph strict (assemble b p)).card *
        u^(∑ e ∈ successes A D.digraph strict (assemble b p), arcInterval A D.digraph (assemble b p) e)
    simp_rw [L]
    rw [← Finset.mul_sum]
    congr 1
    calc
      _ = ∑ J ∈ (variableSuccess A D.digraph b).powerset,
          ∑ p : V → Fin m, if J ⊆ acceptedPositions A D.digraph b p strict
            then (t*u-1)^J.card else 0 := by
        refine Finset.sum_congr rfl (fun J hJ => ?_)
        rw [selected_position_count A D b strict J (Finset.mem_powerset.mp hJ),Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by split <;> simp)
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [← Finset.sum_filter]
        have he : ((variableSuccess A D.digraph b).powerset.filter
            (fun J => J ⊆ acceptedPositions A D.digraph b p strict)) =
            (acceptedPositions A D.digraph b p strict).powerset := by
          ext J
          simp only [Finset.mem_filter,Finset.mem_powerset]
          exact ⟨And.right,fun h => ⟨h.trans (Finset.filter_subset _ _),h⟩⟩
        rw [he,subsets_weight]
  · simp [h,basePositionEquiv,assemble,Label.level]

/-- Position reciprocity for both the common and interval
weights, with all base assignments retained. -/
theorem refined_position_reciprocity (A : RightAction G Q) (D : RankedDigraph V E G)
    (ℓ k m : ℕ) (t u : ℚ) :
    (-1 : ℚ)^Fintype.card V * (refinedPositions A D false ℓ k t u).eval (-(m:ℚ)) =
      refined A D.digraph true ℓ k m t u := by
  rw [← refinedPositions_nat]
  classical
  simp only [refinedPositions,eval_finset_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split
  next h =>
    simp only [if_pos h,eval_mul,eval_C,eval_finset_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    letI := positionOrder D (↑J)
    have hrec := OrderPolynomial.reciprocity (P := PositionOrder D.digraph (↑J)) (m:ℚ)
    rw [position_card] at hrec
    rw [positionPolynomial,positionPolynomial,hrec]
    rw [show (-1 : ℚ)^Fintype.card V * (-1)^Fintype.card V = 1 by
      rw [← pow_add,show Fintype.card V+Fintype.card V = 2*Fintype.card V by omega,pow_mul]
      norm_num]
    ring
  next h => simp [h]

end Saf
