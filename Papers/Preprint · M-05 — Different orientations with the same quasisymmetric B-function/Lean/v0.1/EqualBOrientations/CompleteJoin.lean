import EqualBOrientations.GadgetReachability

namespace EqualBOrientations

open Finset
open scoped BigOperators Classical

noncomputable section

variable {V W Q A : Type*} [Fintype V] [Fintype W] [Fintype Q] [CommSemiring A]

def completeJoin (a : V → V → Bool) (b : W → W → Bool) : V ⊕ W → V ⊕ W → Bool
  | .inl x, .inl y => a x y
  | .inr x, .inr y => b x y
  | .inl _, .inr _ => true
  | .inr _, .inl _ => false

def multiplicity {X : Type*} [Fintype X] (f : X → Q) (c : Q) : ℕ :=
  ((univ : Finset X).filter fun x => f x = c).card

private theorem product_by_multiplicity {X : Type*} [Fintype X]
    (f : X → Q) (weight : Q → A) :
    (∏ x, weight (f x)) = ∏ c, weight c ^ multiplicity f c := by
  have he (S : Finset X) :
      (∏ x ∈ S, weight (f x)) = ∏ c, weight c ^ (S.filter fun x => f x = c).card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        rw [prod_insert ha, ih]
        have hf (c : Q) : ((insert a S).filter fun x => f x = c).card =
            (S.filter fun x => f x = c).card + if f a = c then 1 else 0 := by
          by_cases h : f a = c
          · rw [filter_insert, if_pos h, card_insert_of_notMem]
            · simp [h]
            · exact fun hh => ha (mem_filter.mp hh).1
          · simp [filter_insert, h]
        simp_rw [hf, pow_add, prod_mul_distrib]
        have hu (c : Q) : weight c ^ (if f a = c then 1 else 0) =
            if c = f a then weight (f a) else 1 := by
          by_cases h : c = f a
          · simp [h]
          · simp [h, Ne.symm h]
        simp_rw [hu]
        rw [prod_eq_single (f a)]
        · simp [mul_comm]
        · intro c _ hc
          simp [hc]
        · simp
  exact he univ

/-- Each ordered color pair contributes exactly the product of its
two color multiplicities among the new arcs of the join. -/
theorem completeJoin_cross_factor (M : Q → Q → A) (f : V → Q) (g : W → Q) :
    (∏ x, ∏ y, M (f x) (g y)) =
      ∏ c, ∏ d, M c d ^ (multiplicity f c * multiplicity g d) := by
  simp_rw [product_by_multiplicity g]
  rw [product_by_multiplicity f]
  apply prod_congr rfl
  intro c _
  rw [← prod_pow]
  simp [← pow_mul, Nat.mul_comm]

def ColorProfile (X Q : Type*) [Fintype X] := Q → Fin (Fintype.card X + 1)

def coloringProfile {X : Type*} [Fintype X] (f : X → Q) : ColorProfile X Q :=
  fun c => ⟨multiplicity f c, by
    have h := card_le_univ ((univ : Finset X).filter fun x => f x = c)
    unfold multiplicity
    omega⟩

def profileWeight {X : Type*} [Fintype X] (a : X → X → Bool) (M : Q → Q → A)
    (α : ColorProfile X Q) : A :=
  ∑ f : X → Q, if coloringProfile f = α then
    (∏ x, ∏ y, if a x y then M (f x) (f y) else 1) else 0

private def joinColorEquiv : ((V ⊕ W) → Q) ≃ (V → Q) × (W → Q) where
  toFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  invFun f := Sum.elim f.1 f.2
  left_inv f := by funext x; cases x <;> rfl
  right_inv f := by rcases f with ⟨f, g⟩; rfl

def joinProfileFactor (M : Q → Q → A) (x : Q → A)
    (α : ColorProfile V Q) (β : ColorProfile W Q) : A :=
  (∏ c, x c ^ ((α c).val + (β c).val)) *
    ∏ c, ∏ d, M c d ^ ((α c).val * (β d).val)

/-- The manuscript's full multiplicity expansion for a directed
complete join. The profile weights contain only the arcs internal
to their own factors. -/
theorem colorPartition_completeJoin (a : V → V → Bool) (b : W → W → Bool)
    (M : Q → Q → A) (x : Q → A) :
    colorPartition (completeJoin a b) M (fun _ => x) =
      ∑ α : ColorProfile V Q, ∑ β : ColorProfile W Q,
        profileWeight a M α * profileWeight b M β * joinProfileFactor M x α β := by
  let U (f : V → Q) := ∏ x, ∏ y, if a x y then M (f x) (f y) else 1
  let T (g : W → Q) := ∏ x, ∏ y, if b x y then M (g x) (g y) else 1
  let F := joinProfileFactor (V := V) (W := W) M x
  have split :
      colorPartition (completeJoin a b) M (fun _ => x) =
        ∑ f : V → Q, ∑ g : W → Q, U f * T g * F (coloringProfile f) (coloringProfile g) := by
    unfold colorPartition
    rw [← Fintype.sum_prod_type]
    apply Fintype.sum_equiv joinColorEquiv
    intro f
    let f₁ := f ∘ Sum.inl
    let f₂ := f ∘ Sum.inr
    simp only [Fintype.prod_sum_type, prod_mul_distrib, completeJoin, if_true, if_false,
      prod_const_one, one_mul, joinColorEquiv, U, T, F, joinProfileFactor, coloringProfile]
    rw [product_by_multiplicity (f := f₁) x, product_by_multiplicity (f := f₂) x,
      completeJoin_cross_factor M f₁ f₂]
    simp only [pow_add, prod_mul_distrib]
    ac_rfl
  rw [split]
  unfold profileWeight
  let X (α : ColorProfile V Q) (f : V → Q) := if coloringProfile f = α then U f else 0
  let Y (β : ColorProfile W Q) (g : W → Q) := if coloringProfile g = β then T g else 0
  change _ = ∑ α, ∑ β, (∑ f, X α f) * (∑ g, Y β g) * F α β
  simp only [sum_mul, mul_sum]
  have rearrange :
      (∑ α, ∑ β, ∑ f : V → Q, ∑ g : W → Q, X α f * Y β g * F α β) =
        ∑ f : V → Q, ∑ g : W → Q, ∑ α, ∑ β, X α f * Y β g * F α β := by
    simp_rw [sum_comm (s := (univ : Finset (ColorProfile W Q))) (t := (univ : Finset (V → Q)))]
    rw [sum_comm (s := (univ : Finset (ColorProfile V Q))) (t := (univ : Finset (V → Q)))]
    simp_rw [sum_comm (s := (univ : Finset (ColorProfile W Q))) (t := (univ : Finset (W → Q)))]
    simp_rw [sum_comm (s := (univ : Finset (ColorProfile V Q))) (t := (univ : Finset (W → Q)))]
  rw [rearrange]
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro g _
  simp [X, Y, ite_mul, mul_ite]

theorem completeJoin_profile_congr (a a' : V → V → Bool) (b b' : W → W → Bool)
    (M : Q → Q → A) (x : Q → A)
    (ha : ∀ α, profileWeight a M α = profileWeight a' M α)
    (hb : ∀ β, profileWeight b M β = profileWeight b' M β) :
    colorPartition (completeJoin a b) M (fun _ => x) =
      colorPartition (completeJoin a' b') M (fun _ => x) := by
  rw [colorPartition_completeJoin, colorPartition_completeJoin]
  simp_rw [ha, hb]

end
end EqualBOrientations
