import Saf.OrderedFComponents

open scoped BigOperators
open Polynomial

namespace Saf.OrderedWitness

open FVertex FArc

variable {G Q : Type*} [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q] [DecidableLE Q]

noncomputable def minusOneReal {V E : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype E] [LinearOrder E] (A : RightAction G Q) (D : GainDigraph V E G) (z : ℝ) : ℝ :=
  Polynomial.eval₂ (Rat.castHom ℝ) (-z) (negativeF A D)

def fSelection (r : ℕ) (S : Finset FArc) : Finset (FDecoratedEdge r) :=
  fInCore r (fChosen S)

theorem fSelection_cycle_membership (r : ℕ) (S : Finset FArc) (e : FArc) (he : e∈fCycle) :
    Sum.inl e∈fSelection r S ↔ e∈S := by
  rw [fSelection,fInCore_mem_left,fChosen,Finset.mem_union]
  have h : e∉fRequired := by cases e <;> simp_all [fCycle,fRequired]
  simp [h]

theorem fSelection_injective (r : ℕ) :
    Set.InjOn (fSelection r) (↑fCycleChoices) := by
  intro S hS T hT h
  have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have ht := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  ext e
  by_cases he : e∈fCycle
  · rw [← fSelection_cycle_membership r S e he,← fSelection_cycle_membership r T e he,h]
  · exact iff_of_false (fun h => he (hs h)) (fun h => he (ht h))

theorem fSelection_image (G : Type*) [Group G] (r : ℕ) :
    (Finset.univ : Finset (FDecoratedEdge r)).powerset.filter
      (fun J => Dijoin (fDecorated G r) (↑J)) = fCycleChoices.image (fSelection r) := by
  classical
  ext J
  constructor
  · intro hJ
    have hD : Dijoin (fDecorated G r) (↑J) := (Finset.mem_filter.mp hJ).2
    let S := fCycle.filter (fun e => Sum.inl e∈J)
    have hEq : fSelection r S=J := by
      ext e
      cases e with
      | inr a =>
        exact iff_of_true (fInCore_mem_right r _ a) (fDecorated_arms_forced G r (↑J) hD a)
      | inl e =>
        by_cases he : e∈fCycle
        · rw [fSelection_cycle_membership r S e he]
          simp [S,he]
        · have hCore := (fDecorated_dijoin G r (↑J)).mp hD |>.2
          have hForced := (fCore_dijoin (G := G) (Sum.inl ⁻¹' (↑J : Set (FDecoratedEdge r)))).mp hCore
          cases e <;> simp_all [fCycle,fSelection,fInCore_mem_left,fChosen,fRequired]
    have hP := (fChosen_dijoin (G := G) S).mp
      ((fInCore_dijoin_iff G r (fChosen S)).mp (hEq.symm ▸ hD))
    exact Finset.mem_image.mpr ⟨S,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),hP⟩,hEq⟩
  · intro h
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (fInCore_dijoin_iff G r (fChosen S)).mpr
        ((fChosen_dijoin (G := G) S).mpr (Finset.mem_filter.mp hS).2)⟩

theorem fSelection_card (r : ℕ) (S : Finset FArc) (hS : S⊆fCycle) :
    (fSelection r S).card+fMissing S=16*r+8 := by
  have hD : Disjoint fRequired S := Finset.disjoint_left.mpr (fun e he hs => by
    have hC := hS hs
    cases e <;> simp_all [fRequired,fCycle])
  rw [fSelection,fInCore_card,fChosen,Finset.card_union_of_disjoint hD]
  have hM := Finset.card_sdiff_add_card_eq_card hS
  change fMissing S+S.card=fCycle.card at hM
  have hE : fRequired.card=2 := by decide
  have hC : fCycle.card=6 := by decide
  omega

theorem fSelection_signed_weight (r : ℕ) [LinearOrder (FDecoratedEdge r)] [LinearOrder FArc]
    (S : Finset FArc) (hS : S⊆fCycle) (z s : ℝ) :
    let J := fSelection r S
    let c := componentsCard (fDecorated G r) J
    z*(((-1:ℝ)^(Fintype.card (FDecoratedVertex r)-1+J.card+(c-1))/s^c)*(-z)^(c-1)) =
      fCycleCoefficient (z/s) S := by
  dsimp only
  let J := fSelection r S
  let c := componentsCard (fDecorated G r) J
  let j := fMissing S
  let N := 16*r+8
  have hc : c=max 1 j := fDecorated_component_number r S hS
  have hN := (fDecorated_order r).1
  have hJ : J.card+j=N := fSelection_card r S hS
  have hPos : 0<c := by omega
  have hsigned :
      z*(((-1:ℝ)^(N-1+J.card+(c-1))/s^c)*(-z)^(c-1))=
        (-1:ℝ)^(N-1+J.card)*(z/s)^c := by
    rw [neg_eq_neg_one_mul,mul_pow,pow_add,div_pow]
    have hEven : (-1:ℝ)^(c-1)*(-1)^(c-1)=1 := by
      rw [← mul_pow]
      norm_num
    have hZ : z*z^(c-1)=z^c := by
      rw [← pow_succ',show c-1+1=c by omega]
    calc
      _ = ((-1:ℝ)^(N-1+J.card)*((-1)^(c-1)*(-1)^(c-1))*(z*z^(c-1))/s^c := by ring
      _ = _ := by rw [hEven,hZ,mul_one]; ring
  change z*(((-1:ℝ)^(Fintype.card (FDecoratedVertex r)-1+J.card+(c-1))/s^c)*(-z)^(c-1))=_
  rw [hN,hsigned]
  change (-1:ℝ)^(N-1+J.card)*(z/s)^c=_
  unfold fCycleCoefficient
  change _ = if j=0 then -(z/s) else (-1)^(j-1)*(z/s)^j
  by_cases hj : j=0
  · have hC₁ : c=1 := by omega
    have hParity : N-1+J.card=2*(N-1)+1 := by dsimp [N] at *; omega
    rw [if_pos hj,hC₁,pow_one,hParity,pow_add,pow_mul]
    norm_num
  · have hcj : c=j := by omega
    have hParity : N-1+J.card=2*J.card+(j-1) := by omega
    rw [if_neg hj,hcj,hParity,pow_add,pow_mul]
    norm_num

/-- The polynomial of the actual decorated digraph evaluated
at a real argument, with the exact core coefficient for every
allowed labelled edge selection. -/
theorem fDecorated_eval_subsets (A : RightAction G Q) (r : ℕ)
    [LinearOrder (FDecoratedEdge r)] [LinearOrder FArc] (z : ℝ) :
    z*minusOneReal A (fDecorated G r) z=
      ∑ S∈fCycleChoices, fCycleCoefficient (z/Fintype.card Q) S*
        ((successfulSubsets (successOn A (fDecorated G r)) (fSelection r S)).card:ℝ) := by
  classical
  unfold minusOneReal negativeF normalizedNegative
  rw [eval₂_finset_sum,Finset.mul_sum,fSelection_image,
    Finset.sum_image (fun J hJ K hK h => fSelection_injective r hJ hK h)]
  apply Finset.sum_congr rfl
  intro S hS'
  rw [eval₂_monomial]
  push_cast
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
  have hw := fSelection_signed_weight (G := G) r S hsub z (Fintype.card Q:ℝ)
  dsimp only at hw
  rw [← hw]
  ring

end Saf.OrderedWitness
