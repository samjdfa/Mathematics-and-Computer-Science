import EqualBOrientations.AlternatingTheorem
import EqualBOrientations.AugmentedConnectivity

namespace EqualBOrientations

open Finset
open scoped BigOperators Classical

noncomputable section

private theorem colorPartition_rename {V Q A : Type*} [Fintype V] [Fintype Q] [CommSemiring A]
    (e : Equiv.Perm V) (arc : V → V → Bool) (M : Q → Q → A) (w : V → Q → A) :
    colorPartition (fun x y => arc (e x) (e y)) M (fun x => w (e x)) =
      colorPartition arc M w := by
  let coloring : (V → Q) ≃ (V → Q) where
    toFun f := f ∘ e.symm
    invFun f := f ∘ e
    left_inv f := by funext x; simp
    right_inv f := by funext x; simp
  unfold colorPartition
  apply Fintype.sum_equiv coloring
  intro f
  congr 1
  · apply Fintype.prod_equiv e
    intro x
    simp [coloring]
  · apply Fintype.prod_equiv e
    intro x
    apply Fintype.prod_equiv e
    intro y
    simp [coloring]

def roleB {V : Type*} [Fintype V] (arc : V → V → Bool) (source : V → Bool) (q : ℕ) :
    MvPolynomial ((Fin q × Bool) ⊕ Bool) ℕ :=
  colorPartition arc
    (comparisonWeight (MvPolynomial.X (.inr false)) (MvPolynomial.X (.inr true)))
    (fun x (c : Fin q) => MvPolynomial.X (.inl (c, source x)))

private def joinedFlip : Equiv.Perm JoinedVertex where
  toFun := flipHalf
  invFun := flipHalf
  left_inv x := by rcases x with ⟨b, x⟩; cases b <;> rfl
  right_inv x := by rcases x with ⟨b, x⟩; cases b <;> rfl

private def augmentedFlip (t : ℕ) : Equiv.Perm (AugmentedVertex t) where
  toFun := flipAugmented
  invFun := flipAugmented
  left_inv x := by rcases x with ⟨b, x⟩ | ⟨b, x⟩ <;> cases b <;> rfl
  right_inv x := by rcases x with ⟨b, x⟩ | ⟨b, x⟩ <;> cases b <;> rfl

theorem joined_roleB_reverse (q : ℕ) :
    roleB joinedArc joinedSource q = roleB (fun x y => joinedArc y x) (fun x => !joinedSource x) q := by
  unfold roleB
  let x : Fin q → Bool → MvPolynomial ((Fin q × Bool) ⊕ Bool) ℕ :=
    fun c b => MvPolynomial.X (.inl (c, b))
  let M : Fin q → Fin q → MvPolynomial ((Fin q × Bool) ⊕ Bool) ℕ :=
    comparisonWeight (MvPolynomial.X (.inr false)) (MvPolynomial.X (.inr true))
  have weights (v : JoinedVertex) (c : Fin q) :
      separatedWeight (fun c => x c true) (fun c => x c false) (joinedSource v) c =
        x c (joinedSource v) := by cases joinedSource v <;> rfl
  have id := joined_separated_opposite (Q := Fin q)
    (MvPolynomial.X (.inr false) : MvPolynomial ((Fin q × Bool) ⊕ Bool) ℕ)
    (MvPolynomial.X (.inr true)) (fun c => x c true) (fun c => x c false)
  simp_rw [weights] at id
  change colorPartition joinedArc M (fun v c => x c (joinedSource v)) =
    colorPartition (fun a b => joinedArc b a) M (fun v c => x c (!joinedSource v))
  rw [id]
  convert colorPartition_rename joinedFlip (fun a b => joinedArc b a) M
    (fun v c => x c (!joinedSource v)) using 2
  funext v c
  rcases v with ⟨b, v⟩
  cases b <;> cases hv : stubSource v <;> simp [joinedFlip, flipHalf, joinedSource, hv]

theorem augmented_roleB_reverse (t q : ℕ) :
    roleB (augmentedArc (t := t)) augmentedSource q =
      roleB (fun x y => augmentedArc (t := t) y x) (fun x => !augmentedSource x) q := by
  unfold roleB
  let x : Fin q → Bool → MvPolynomial ((Fin q × Bool) ⊕ Bool) ℕ :=
    fun c b => MvPolynomial.X (.inl (c, b))
  let M : Fin q → Fin q → MvPolynomial ((Fin q × Bool) ⊕ Bool) ℕ :=
    comparisonWeight (MvPolynomial.X (.inr false)) (MvPolynomial.X (.inr true))
  have weights (v : AugmentedVertex t) (c : Fin q) :
      separatedWeight (fun c => x c true) (fun c => x c false) (augmentedSource v) c =
        x c (augmentedSource v) := by cases augmentedSource v <;> rfl
  have id := augmented_separated_opposite (Q := Fin q) t
    (MvPolynomial.X (.inr false) : MvPolynomial ((Fin q × Bool) ⊕ Bool) ℕ)
    (MvPolynomial.X (.inr true)) (fun c => x c true) (fun c => x c false)
  simp_rw [weights] at id
  change colorPartition augmentedArc M (fun v c => x c (augmentedSource v)) =
    colorPartition (fun a b => augmentedArc b a) M (fun v c => x c (!augmentedSource v))
  rw [id]
  convert colorPartition_rename (augmentedFlip t) (fun a b => augmentedArc b a) M
    (fun v c => x c (!augmentedSource v)) using 2
  funext v c
  rcases v with ⟨b, v⟩ | ⟨b, v⟩
  · cases b <;> cases hv : stubSource v <;>
      simp [augmentedFlip, flipAugmented, flipHalf, augmentedSource, joinedSource, hv]
  · cases b <;> rfl

def arcNumber {V : Type*} [Fintype V] (arc : V → V → Bool) : ℕ :=
  ((univ : Finset (V × V)).filter fun p => arc p.1 p.2 = true).card

private theorem arcNumber_sum {V : Type*} [Fintype V] (arc : V → V → Bool) :
    arcNumber arc = ∑ x, ∑ y, if arc x y then 1 else 0 := by
  simp [arcNumber, card_filter, Fintype.sum_prod_type]

theorem augmented_arc_count {t : ℕ} (ht : 0 < t) :
    arcNumber (augmentedArc (t := t)) = 96 + 40 * t + t ^ 2 := by
  have old (x y : JoinedVertex) :
      augmentedArc (t := t) (.inl x) (.inl y) = joinedArc x y := by
    have finite : ∀ x y : JoinedVertex, augmentedArc (t := 0) (.inl x) (.inl y) = joinedArc x y := by decide
    exact finite x y
  have cross₁ (x : JoinedVertex) (i : Fin t) :
      (∑ b : Bool, if augmentedArc (.inl x) (.inr (b, i)) then 1 else 0) =
        if joinedSource x then 1 else 0 := by
    cases h : joinedSource x <;> simp [Fintype.sum_bool, augmentedArc, augmentedAdj, augmentedSource, h]
  have cross₂ (x : JoinedVertex) (i : Fin t) :
      (∑ b : Bool, if augmentedArc (.inr (b, i)) (.inl x) then 1 else 0) =
        if joinedSource x then 0 else 1 := by
    cases h : joinedSource x <;> simp [Fintype.sum_bool, augmentedArc, augmentedAdj, augmentedSource, h]
  have fresh (i j : Fin t) :
      (∑ a : Bool, ∑ b : Bool, if augmentedArc (.inr (a, i)) (.inr (b, j)) then 1 else 0) =
        if missingNew i j then 0 else 1 := by
    by_cases h : missingNew i j <;> simp [Fintype.sum_bool, augmentedArc, augmentedAdj, augmentedSource, h]
  have counts₁ : (∑ x : JoinedVertex, if joinedSource x then 1 else 0) = 21 := by
    simpa [card_filter] using joinedSource_counts true
  have counts₂ : (∑ x : JoinedVertex, if joinedSource x then 0 else 1) = 21 := by
    simpa [card_filter, Bool.eq_false_iff] using joinedSource_counts false
  have freshCount :
      (∑ i : Fin t, ∑ j : Fin t, if missingNew i j then 0 else 1) =
        t ^ 2 - (2 * t - 1) := by
    have hcard := filter_card_add_filter_neg_card_eq_card
      (s := (univ : Finset (Fin t × Fin t))) (p := fun ij => missingNew ij.1 ij.2)
    rw [missing_path_count t ht, card_univ] at hcard
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    rw [pow_two, ← hcard, Nat.add_sub_cancel_left]
    simp [card_filter, Fintype.sum_prod_type]
  rw [arcNumber_sum]
  simp only [AugmentedVertex, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib, old]
  have oldCount : (∑ x : JoinedVertex, ∑ y : JoinedVertex,
      if joinedArc x y then 1 else 0) = 95 := by
    rw [← arcNumber_sum]
    exact joined_arc_count
  have h₁ : (∑ x : JoinedVertex, ∑ b : Bool, ∑ i : Fin t,
      if augmentedArc (.inl x) (.inr (b, i)) then 1 else 0) = 21 * t := by
    simp_rw [sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Fin t))), cross₁]
    rw [sum_comm]
    simp [counts₁, Nat.mul_comm]
  have h₂ : (∑ b : Bool, ∑ i : Fin t, ∑ x : JoinedVertex,
      if augmentedArc (.inr (b, i)) (.inl x) then 1 else 0) = 21 * t := by
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset JoinedVertex)), cross₂, counts₂]
    simp [Nat.mul_comm]
  have h₃ : (∑ a : Bool, ∑ i : Fin t, ∑ b : Bool, ∑ j : Fin t,
      if augmentedArc (.inr (a, i)) (.inr (b, j)) then 1 else 0) =
        t ^ 2 - (2 * t - 1) := by
    calc
      _ = ∑ i : Fin t, ∑ a : Bool, ∑ b : Bool, ∑ j : Fin t,
        if augmentedArc (.inr (a, i)) (.inr (b, j)) then 1 else 0 := sum_comm
      _ = ∑ i : Fin t, ∑ a : Bool, ∑ j : Fin t, ∑ b : Bool,
        if augmentedArc (.inr (a, i)) (.inr (b, j)) then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro a _
        exact sum_comm
      _ = ∑ i : Fin t, ∑ j : Fin t, ∑ a : Bool, ∑ b : Bool,
        if augmentedArc (.inr (a, i)) (.inr (b, j)) then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        exact sum_comm
      _ = _ := by simp only [fresh, freshCount]
  rw [oldCount, h₁, h₂, h₃]
  rw [← augmented_edge_arithmetic ht]
  omega

private theorem joined_no_small_cut (D : Finset JoinedVertex) (hD : D.card < 2) :
    ¬ Separates joinedAdj D := by
  rintro ⟨A, B, hA, hB, dis, cover, cut⟩
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have survives (x : JoinedVertex) (hx : x ∈ A ∪ B) : x ∉ D := by simpa [cover] using hx
  have select : ∃ d : Option JoinedVertex, d.toFinset = D := by
    by_cases he : D = ∅
    · exact ⟨none, by simp [he]⟩
    · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr he
      exact ⟨some x, by simpa using eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
        (by simpa using (show D.card ≤ 1 by omega) : D.card ≤ ({x} : Finset JoinedVertex).card)⟩
  obtain ⟨d, hd⟩ := select
  have p := joined_connected_after_one (deleted := d) (x := a) (y := b)
    (by simpa [hd] using survives a (mem_union_left B ha))
    (by simpa [hd] using survives b (mem_union_right A hb))
  have hmem : b ∈ A := by
    induction p with
    | refl => exact ha
    | tail _ h ih =>
        have hn : _ ∉ D := by simpa [hd] using h.2.1
        have hc : _ ∈ A ∪ B := by simpa [cover] using hn
        rcases mem_union.mp hc with g | g
        · exact g
        · have hf := cut _ ih _ g
          exact (Bool.false_ne_true (hf.symm.trans h.2.2)).elim
  exact disjoint_left.mp dis hmem hb

private theorem joined_cut_attained :
    ∃ D : Finset JoinedVertex, Separates joinedAdj D ∧ D.card = 2 := by
  let D : Finset JoinedVertex := {(true, terminal false), (true, terminal true)}
  let A := (univ : Finset JoinedVertex).filter fun x => x.1 = false
  let B := (univ : Finset JoinedVertex).filter fun x => x.1 = true ∧ x ∉ D
  have hD : D.card = 2 := by decide
  have ha : A.Nonempty := ⟨(false, terminal false), by simp [A]⟩
  have hb : B.Nonempty := ⟨(true, pairVertex (.inl 0)), by decide⟩
  refine ⟨D, ⟨A, B, ha, hb, ?_, ?_, ?_⟩, hD⟩
  · apply disjoint_left.mpr
    intro x hx hy
    have h := (mem_filter.mp hx).2
    have h' := (mem_filter.mp hy).2.1
    rw [h'] at h
    contradiction
  · ext ⟨b, x⟩
    cases b <;> simp [A, B, D]
  · intro x hx y hy
    have hs : x.1 ≠ y.1 := by rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2.1]; decide
    have hxD : x ∉ D := by
      rcases x with ⟨b, x⟩
      have hb := (mem_filter.mp hx).2
      simp [D, hb]
    have hyD := (mem_filter.mp hy).2.2
    by_contra h
    have edge : joinedAdj x y = true := by
      cases he : joinedAdj x y with
      | false => exact (h he).elim
      | true => rfl
    exact receiving_terminals_separate hs (Relation.ReflTransGen.single ⟨hxD, hyD, edge⟩)

theorem alternating_joined_main :
    Fintype.card JoinedVertex = 42 ∧ arcNumber joinedArc = 95 ∧
    (∀ D, Separates joinedAdj D → 2 ≤ D.card) ∧
    (∃ D, Separates joinedAdj D ∧ D.card = 2) ∧
    (∀ e : Equiv.Perm JoinedVertex, (∀ x y, joinedAdj (e x) (e y) = joinedAdj x y) → ∀ x, e x = x) ∧
    (∀ e : Equiv.Perm JoinedVertex, ¬ ∀ x y, joinedArc (e x) (e y) = joinedArc y x) ∧
    (∀ x y, joinedArc x y = true → joinedSource x = true ∧ joinedSource y = false) ∧
    ∀ q, roleB joinedArc joinedSource q = roleB (fun x y => joinedArc y x) (fun x => !joinedSource x) q := by
  exact ⟨joined_vertex_count, joined_arc_count, fun D h => by
    by_contra hn
    exact joined_no_small_cut D (by omega) h, joined_cut_attained, joined_rigid,
    joined_not_isomorphic_to_reverse, joined_alternating, joined_roleB_reverse⟩

theorem alternating_augmented_main {t : ℕ} (ht : 0 < t) :
    Fintype.card (AugmentedVertex t) = 42 + 2 * t ∧
    arcNumber (augmentedArc (t := t)) = 96 + 40 * t + t ^ 2 ∧
    (∀ D, Separates (augmentedAdj (t := t)) D → t + 3 ≤ D.card) ∧
    (∃ D, Separates (augmentedAdj (t := t)) D ∧ D.card = t + 3) ∧
    (∀ e : Equiv.Perm (AugmentedVertex t),
      (∀ x y, augmentedAdj (e x) (e y) = augmentedAdj x y) → ∀ x, e x = x) ∧
    (∀ e : Equiv.Perm (AugmentedVertex t), ¬ ∀ x y, augmentedArc (e x) (e y) = augmentedArc y x) ∧
    (∀ x y : AugmentedVertex t, augmentedArc x y = true → augmentedSource x = true ∧ augmentedSource y = false) ∧
    ∀ q, roleB (augmentedArc (t := t)) augmentedSource q =
      roleB (fun x y => augmentedArc y x) (fun x => !augmentedSource x) q := by
  exact ⟨augmented_vertex_count t, augmented_arc_count ht, fun D h => by
    by_contra hn
    exact augmented_no_small_cut ht D (by omega) h, augmented_cut_attained ht, augmented_rigid ht,
    augmented_not_isomorphic_reverse ht, augmented_alternating, augmented_roleB_reverse t⟩

end
end EqualBOrientations
