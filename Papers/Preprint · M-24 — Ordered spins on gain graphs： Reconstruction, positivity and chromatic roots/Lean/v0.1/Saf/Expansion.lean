import Saf.Closure

open scoped BigOperators

namespace Saf

variable {V E G Q : Type*} [Group G] [PartialOrder Q]

/-- Integer-parameter assignments satisfying all level inequalities
and making every selected arc successful. -/
noncomputable def selectedCount [Fintype V] [Fintype Q] (A : RightAction G Q)
    (D : GainDigraph V E G) (strict : Bool) (ℓ k m : ℕ) (S : Finset E) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : V → Label Q ℓ k m =>
    (∀ e, (f (D.tail e)).level ≤ (f (D.head e)).level) ∧
    (∀ e ∈ S, successful A strict (D.gain e) (f (D.tail e)) (f (D.head e))))).card

theorem subsets_weight {E R : Type*} [DecidableEq E] [CommRing R]
    (S : Finset E) (t : R) :
    (∑ B ∈ S.powerset, (t-1)^B.card) = t^S.card := by
  calc
    _ = ∑ B ∈ S.powerset,
        (∏ _ ∈ B, (t-1)) * (∏ _ ∈ S \ B, (1 : R)) := by simp
    _ = ∏ _ ∈ S, ((t-1) + 1) := by rw [Finset.prod_add]
    _ = _ := by simp

private theorem restrict_powerset [Fintype E] {R : Type*} [CommRing R]
    (S : Finset E) (t : R) :
    (∑ B ∈ (Finset.univ : Finset E).powerset, if B ⊆ S then (t-1)^B.card else 0) =
      ∑ B ∈ S.powerset, (t-1)^B.card := by
  classical
  rw [← Finset.sum_filter]
  have hf : ((Finset.univ : Finset E).powerset.filter fun B => B ⊆ S) = S.powerset := by
    ext B
    simp [Finset.mem_powerset]
  rw [hf]

/-- Subset expansion before factoring the selected counts into level,
copy and equivariant spin factors. It holds for either comparison. -/
theorem subset_expansion [Fintype V] [Fintype E] [Fintype Q] [DecidableLE Q]
    {R : Type*} [CommRing R] (A : RightAction G Q) (D : GainDigraph V E G)
    (strict : Bool) (ℓ k m : ℕ) (t : R) :
    refined A D strict ℓ k m t 1 =
      ∑ B ∈ (Finset.univ : Finset E).powerset, (t-1)^B.card *
        (selectedCount A D strict ℓ k m B : R) := by
  classical
  let levelOK (f : V → Label Q ℓ k m) : Prop :=
    ∀ e, (f (D.tail e)).level ≤ (f (D.head e)).level
  let accepts (f : V → Label Q ℓ k m) (B : Finset E) : Prop :=
    ∀ e ∈ B, successful A strict (D.gain e) (f (D.tail e)) (f (D.head e))
  have haccept (f : V → Label Q ℓ k m) (B : Finset E) :
      accepts f B ↔ B ⊆ successes A D strict f := by
    simp [accepts, successes, Finset.subset_iff]
  have hcard (B : Finset E) :
      (selectedCount A D strict ℓ k m B : R) =
        ∑ f : V → Label Q ℓ k m, if levelOK f ∧ accepts f B then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [selectedCount, levelOK, accepts]
  simp only [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold refined
  apply Finset.sum_congr rfl
  intro f _
  change (if levelOK f then
      t ^ (successes A D strict f).card *
        1 ^ (∑ e ∈ successes A D strict f, arcInterval A D f e) else 0) = _
  by_cases hf : levelOK f
  · simp only [if_pos hf, one_pow, mul_one, hf, true_and, haccept, mul_ite, mul_zero]
    rw [restrict_powerset, subsets_weight]
  · simp [hf]

/-- An equivariant map of the lifted poset is determined by its
values on the identity sheet. -/
structure LiftMap (A : RightAction G Q) (D : GainDigraph V E G) (S : Set E) where
  map : V × G → Q
  equivariant : ∀ p g, map (p.1,p.2*g) = A.act (map p) g
  mono : ∀ x y, LiftLess D S x y → map x ≤ map y

def BaseTests (A : RightAction G Q) (D : GainDigraph V E G) (S : Set E) (b : V → Q) : Prop :=
  ∀ e ∈ S, A.act (b (D.tail e)) (D.gain e) ≤ b (D.head e)

/-- This equivalence supplies the equivariant spin factor in the
one-position subset expansion. -/
def liftMapEquiv (A : RightAction G Q) (D : GainDigraph V E G) (S : Set E) :
    LiftMap A D S ≃ {b : V → Q // BaseTests A D S b} where
  toFun f := ⟨fun v => f.map (v,1), by
    intro e he
    have hedge : LiftArc D S (D.tail e, D.gain e * 1) (D.head e,1) :=
      ⟨e,he,rfl,rfl,rfl⟩
    have hmono := f.mono _ _ ⟨1, by decide, .cons hedge (.nil _)⟩
    have htransport := f.equivariant (D.tail e,1) (D.gain e)
    simp only [Prod.fst, Prod.snd, one_mul] at htransport
    rw [← htransport]
    simpa only [mul_one] using hmono⟩
  invFun b :=
    { map := fun p => A.act (b.val p.1) p.2
      equivariant := fun p g => (A.act_mul (b.val p.1) p.2 g).symm
      mono := by
        intro x y h
        obtain ⟨n,_,p⟩ := h
        obtain ⟨g,hg,hx⟩ := LiftArc.project p
        change A.act (b.val x.1) x.2 ≤ A.act (b.val y.1) y.2
        rw [hx, ← A.act_mul]
        exact (A.act_le_iff _ _ _).mpr (hg.ordered A b.val b.property) }
  left_inv f := by
    have h : (fun p : V × G => A.act (f.map (p.1,1)) p.2) = f.map := by
      funext p
      have he := f.equivariant (p.1,1) p.2
      simpa only [Prod.fst, Prod.snd, one_mul, Prod.eta] using he.symm
    cases f
    cases h
    rfl
  right_inv b := Subtype.ext (funext (fun v => A.act_one (b.val v)))

end Saf
