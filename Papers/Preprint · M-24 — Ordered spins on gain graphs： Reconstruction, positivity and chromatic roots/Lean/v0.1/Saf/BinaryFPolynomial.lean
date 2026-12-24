import Saf.BinaryFComponents

open scoped BigOperators
open Polynomial

namespace Saf.OrderedWitness

open FArc

variable {G Q : Type*} [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q] [DecidableLE Q]

def binaryFSelection (h : ℕ) (S : Finset FArc) : Finset (BinaryFEdge h) :=
  binaryFInCore h (fChosen S)

theorem binaryFSelection_cycle_mem (h : ℕ) (S : Finset FArc) (e : FArc) (he : e∈fCycle) :
    Sum.inl e∈binaryFSelection h S ↔ e∈S := by
  rw [binaryFSelection,binaryFInCore_left,← fInCore_mem_left 0,← fSelection]
  exact fSelection_cycle_membership 0 S e he

theorem binaryFSelection_inj (h : ℕ) :
    Set.InjOn (binaryFSelection h) (↑fCycleChoices) := by
  intro S hS T hT he
  have hSub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hSub' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  ext e
  by_cases hx : e∈fCycle
  · rw [← binaryFSelection_cycle_mem h S e hx,← binaryFSelection_cycle_mem h T e hx,he]
  · exact iff_of_false (fun hn => hx (hSub hn)) (fun hn => hx (hSub' hn))

theorem binaryFSelection_range (G : Type*) [Group G] (h : ℕ) :
    (Finset.univ : Finset (BinaryFEdge h)).powerset.filter (fun J => Dijoin (binaryFGraph G h) (↑J)) =
      fCycleChoices.image (binaryFSelection h) := by
  classical
  ext K
  constructor
  · intro hk
    have hD := (Finset.mem_filter.mp hk).2
    obtain ⟨hArms,hCore⟩ := (binaryF_dijoin G h (↑K)).mp hD
    let S := fCycle.filter (fun e => Sum.inl e∈K)
    have hEq : binaryFSelection h S=K := by
      ext e
      cases e with
      | inr e => exact iff_of_true (binaryFInCore_right h _ e) (hArms e)
      | inl e =>
        by_cases he : e∈fCycle
        · rw [binaryFSelection_cycle_mem h S e he]
          simp [S,he]
        · have hF := (fCore_dijoin (G := G) _).mp hCore
          cases e <;> simp_all [fCycle,binaryFSelection,binaryFInCore_left,fChosen,fRequired]
    have hPre : (Sum.inl ⁻¹' (↑K : Set (BinaryFEdge h)))=↑(fChosen S) := by
      rw [← hEq]
      exact Set.ext fun e => binaryFInCore_left h (fChosen S) e
    rw [hPre] at hCore
    exact Finset.mem_image.mpr ⟨S,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),(fChosen_dijoin (G := G) S).mp hCore⟩,hEq⟩
  · intro hk
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),?_⟩
    apply (binaryF_dijoin G h _).mpr
    refine ⟨binaryFInCore_right h (fChosen S),?_⟩
    have he : (Sum.inl ⁻¹' (↑(binaryFSelection h S) : Set (BinaryFEdge h)))=↑(fChosen S) :=
      Set.ext fun e => binaryFInCore_left h (fChosen S) e
    rw [he]
    exact (fChosen_dijoin (G := G) S).mpr (Finset.mem_filter.mp hS).2

theorem binaryFSelection_components (h : ℕ) [LinearOrder FArc] [LinearOrder (BinaryFEdge h)]
    (S : Finset FArc) (hs : S⊆fCycle) :
    componentsCard (binaryFGraph G h) (binaryFSelection h S)=max 1 (fMissing S) := by
  classical
  letI : LinearOrder (FDecoratedEdge 0) := LinearOrder.lift'
    (Fintype.equivFin (FDecoratedEdge 0)) (Fintype.equivFin (FDecoratedEdge 0)).injective
  rw [binaryFSelection,binaryF_components,← fDecorated_components (G := G) 0]
  exact fDecorated_component_number 0 S hs

theorem binaryFSelection_card (h : ℕ) (S : Finset FArc) (hs : S⊆fCycle) :
    (binaryFSelection h S).card+fMissing S=Fintype.card (BinaryFVertex h) := by
  have hu := fSelection_card 0 S hs
  rw [fSelection,fInCore_card] at hu
  have hz : 0*(16:ℕ)=0 := by simp
  simp at hu
  have hV : Fintype.card FVertex=8 := by decide
  rw [binaryFSelection,binaryFInCore_card]
  change _ = Fintype.card (FVertex ⊕ (FSite × BinaryVertex h))
  simp [FSite,hV]
  omega

noncomputable def fUnsignedFactor (s z : ℝ) (S : Finset FArc) : ℝ :=
  if fMissing S=0 then -1/s else (-1)^(fMissing S-1)*(z/s)^(fMissing S-1)/s

theorem fUnsignedFactor_with_z (s z : ℝ) (S : Finset FArc) :
    z*fUnsignedFactor s z S=fCycleCoefficient (z/s) S := by
  unfold fUnsignedFactor fCycleCoefficient
  split
  · ring
  · rename_i h
    have he : fMissing S=fMissing S-1+1 := by omega
    conv_rhs => rw [he,pow_succ]
    ring

private theorem binaryFSelection_scalar (h : ℕ) [LinearOrder FArc] [LinearOrder (BinaryFEdge h)]
    (S : Finset FArc) (hs : S⊆fCycle) (s z : ℝ) :
    let K := binaryFSelection h S
    let c := componentsCard (binaryFGraph G h) K
    (-1:ℝ)^(Fintype.card (BinaryFVertex h)-1+K.card+(c-1))/s^c * (-z)^(c-1) =
      fUnsignedFactor s z S := by
  dsimp only
  let K := binaryFSelection h S
  let c := componentsCard (binaryFGraph G h) K
  let n := Fintype.card (BinaryFVertex h)
  let j := fMissing S
  have hc : c=max 1 j := binaryFSelection_components h S hs
  have hn : K.card+j=n := binaryFSelection_card h S hs
  have hPos : 0<n := Fintype.card_pos_iff.mpr ⟨.inl FVertex.source⟩
  change (-1:ℝ)^(n-1+K.card+(c-1))/s^c*(-z)^(c-1)=fUnsignedFactor s z S
  by_cases hJ : j=0
  · have he : n-1+K.card=2*(n-1)+1 := by omega
    have hc' : c=1 := by omega
    rw [hc',Nat.sub_self,add_zero,he,pow_add,pow_mul]
    norm_num
    simp [fUnsignedFactor,j,hJ]
  · have hc' : c=j := by omega
    have hSign : n-1+K.card+(j-1)=2*(K.card+(j-1)) := by omega
    rw [hc',hSign,pow_mul]
    norm_num
    have he : j=(j-1)+1 := by omega
    have hS : s^j=s^(j-1)*s := by conv_lhs => rw [he,pow_succ]
    rw [hS,neg_eq_neg_one_mul,mul_pow]
    simp only [fUnsignedFactor,show fMissing S=j from rfl,if_neg hJ,div_pow]
    ring

theorem binaryF_eval_subsets (A : RightAction G Q) (h : ℕ) [LinearOrder FArc] [LinearOrder (BinaryFEdge h)]
    (z : ℝ) :
    minusOneReal A (binaryFGraph G h) z=
      ∑ S∈fCycleChoices, fUnsignedFactor (Fintype.card Q) z S*
        ((successfulSubsets (successOn A (binaryFGraph G h)) (binaryFSelection h S)).card:ℝ) := by
  classical
  unfold minusOneReal negativeF normalizedNegative
  rw [eval₂_finset_sum,binaryFSelection_range,
    Finset.sum_image (fun a ha b hb he => binaryFSelection_inj h ha hb he)]
  apply Finset.sum_congr rfl
  intro S hS
  rw [eval₂_monomial]
  push_cast
  rw [← binaryFSelection_scalar (G := G) h S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)]
  ring

end Saf.OrderedWitness
