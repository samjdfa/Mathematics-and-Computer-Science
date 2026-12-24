import Saf.OrderedWitnessTreeGraph

open scoped BigOperators
open Polynomial

namespace Saf.OrderedWitness

theorem product_expand_constant {I R : Type*} [DecidableEq I] [CommRing R]
    (S : Finset I) (c : R) (f : I → R) :
    (∏ i ∈ S, (c+f i))=
      ∑ T ∈ S.powerset, c^(S.card-T.card)*(∏ i ∈ T, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,ih,DualityTests.sum_powerset_insert S a ha]
    have h₀ (T : Finset I) (hT : T∈S.powerset) :
        c^((insert a S).card-T.card)*(∏ i ∈ T, f i)=
          c*(c^(S.card-T.card)*(∏ i ∈ T, f i)) := by
      have hc := Finset.card_le_card (Finset.mem_powerset.mp hT)
      rw [Finset.card_insert_of_notMem ha,show S.card+1-T.card=(S.card-T.card)+1 by omega,pow_succ]
      ring
    have h₁ (T : Finset I) (hT : T∈S.powerset) :
        c^((insert a S).card-(insert a T).card)*(∏ i ∈ insert a T, f i)=
          f a*(c^(S.card-T.card)*(∏ i ∈ T, f i)) := by
      have hn : a∉T := fun h => ha (Finset.mem_powerset.mp hT h)
      rw [Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hn,
        Nat.add_sub_add_right,Finset.prod_insert hn]
      ring
    rw [Finset.sum_congr rfl h₀,Finset.sum_congr rfl h₁,← Finset.mul_sum,← Finset.mul_sum]
    ring

variable {V E G Q : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype E] [LinearOrder E] [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q] [DecidableLE Q]

noncomputable def oneLevelReal (A : RightAction G Q) (D : GainDigraph V E G) (z : ℝ) : ℝ :=
  Polynomial.eval₂ (Rat.castHom ℝ) (-z) (negativeC A D)

/-- On a tree the normalized C polynomial is exactly the mean
of the product of signed edge weights. This proof keeps the
original labelled subsets throughout the expansion. -/
theorem oneLevel_tree_product (A : RightAction G Q) (D : GainDigraph V E G)
    (hTree : SpanningForest D (Finset.univ : Finset E)) (hOrder : Fintype.card V=Fintype.card E+1)
    (z : ℝ) :
    oneLevelReal A D z =
      (∑ f : V → Q, ∏ e : E, edgeFactor z (A.act (f (D.tail e)) (D.gain e)) (f (D.head e)))/
        (Fintype.card Q:ℝ)^(Fintype.card V) := by
  classical
  let s : ℝ := Fintype.card Q
  let d := Fintype.card E
  let all := (Finset.univ : Finset E).powerset
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hRank (J : Finset E) : J.card+componentsCard D J=Fintype.card V := by
    apply forest_card_rank
    intro e he h
    exact hTree e (Finset.mem_univ _) (component_mono D (fun j hj =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,Finset.mem_univ _⟩) h)
  have hCount (J : Finset E) :
      (∑ f : V → Q, if J⊆successOn A D f then (1:ℝ) else 0)=
        ((successfulSubsets (successOn A D) J).card:ℝ) := by
    rw [← Finset.sum_filter]
    simp [successfulSubsets]
  have hTerm (f : V → Q) (J : Finset E) :
      (∏ e ∈ J, s*(if e∈successOn A D f then 1 else 0))=
        if J⊆successOn A D f then s^J.card else 0 := by
    by_cases h : J⊆successOn A D f
    · rw [if_pos h,Finset.prod_congr rfl (fun e he =>
        show s*(if e∈successOn A D f then (1:ℝ) else 0)=s by simp [h he])]
      simp
    · obtain ⟨e,he,hn⟩ : ∃ e∈J, e∉successOn A D f := by
        simpa [Finset.subset_iff] using h
      rw [if_neg h,Finset.prod_eq_zero he (show s*(if e∈successOn A D f then (1:ℝ) else 0)=0 by simp [hn])]
  have hProduct (f : V → Q) :
      (∏ e : E, edgeFactor z (A.act (f (D.tail e)) (D.gain e)) (f (D.head e))) =
        ∑ J ∈ all, if J⊆successOn A D f then (-z)^(d-J.card)*s^J.card else 0 := by
    have he (e : E) : edgeFactor z (A.act (f (D.tail e)) (D.gain e)) (f (D.head e)) =
        -z+s*(if e∈successOn A D f then 1 else 0) := by
      simp only [edgeFactor,successOn,Finset.mem_filter,Finset.mem_univ,true_and,s]
      ring
    simp only [he,product_expand_constant,hTerm,all,d,Finset.card_univ]
    apply Finset.sum_congr rfl
    intro J _
    split <;> simp_all
  have hAll :
      (∑ f : V → Q, ∏ e : E, edgeFactor z (A.act (f (D.tail e)) (D.gain e)) (f (D.head e)))=
        ∑ J ∈ all, (-z)^(d-J.card)*s^J.card*((successfulSubsets (successOn A D) J).card:ℝ) := by
    simp_rw [hProduct]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro J _
    rw [← hCount,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    split <;> simp_all
  rw [hAll,Finset.sum_div]
  unfold oneLevelReal negativeC normalizedNegative
  simp only [Finset.filter_true,eval₂_finset_sum,eval₂_monomial]
  apply Finset.sum_congr rfl
  intro J _
  have hR := hRank J
  have hC : 0<componentsCard D J := Fintype.card_pos_iff.mpr
    ⟨Quotient.mk _ (Classical.choice inferInstance)⟩
  have hd : Fintype.card V-1=d := by unfold d; omega
  have hExp : componentsCard D J-1=d-J.card := by omega
  have hSign : Fintype.card V-1+J.card+(componentsCard D J-1)=2*d := by omega
  rw [hSign,hExp,pow_mul (-1:ℚ)]
  norm_num
  push_cast
  change (((successfulSubsets (successOn A D) J).card:ℝ)/s^componentsCard D J)*
      (-z)^(d-J.card)=
    (-z)^(d-J.card)*s^J.card*((successfulSubsets (successOn A D) J).card:ℝ)/s^Fintype.card V
  rw [← hR,pow_add]
  field_simp

end Saf.OrderedWitness
