import MMS.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

namespace MMS.PrefixCounts

variable {T G : Type*} [DecidableEq T] [DecidableEq G]

/-- A retained family can charge a set of goods only once each,
because the retained triples are disjoint. Only the relevant
role in the triple needs to be present for this count. -/
theorem charge_count (triples : Finset T) (pool : Finset G) (partner : T → Option G)
    (uses : ∀ t ∈ triples, ∃ g ∈ pool, partner t = some g)
    (distinct : ∀ t u g, partner t = some g → partner u = some g → t = u) :
    triples.card ≤ pool.card := by
  classical
  let f (t : triples) : G := Classical.choose (uses t.val t.property)
  have hf (t : triples) : f t ∈ pool ∧ partner t.val = some (f t) :=
    Classical.choose_spec (uses t.val t.property)
  have hinj : Function.Injective f := by
    intro t u h
    exact Subtype.ext (distinct _ _ _ (hf t).2 (h.symm ▸ (hf u).2))
  have hsub : (Finset.univ : Finset triples).image f ⊆ pool := by
    intro g hg
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hg
    exact (hf t).1
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] using hc

private theorem exclusions (chosen earlier best plus good : Finset T)
    (hcover : ∀ t ∈ chosen, t ∉ earlier → t ∉ best → t ∉ plus → t ∈ good) :
    chosen.card ≤ earlier.card + best.card + plus.card + good.card := by
  classical
  have hsub : chosen ⊆ ((earlier ∪ best) ∪ plus) ∪ good := by
    intro t ht
    by_cases he : t ∈ earlier
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ he))
    · by_cases hb : t ∈ best
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hb))
      · by_cases hp : t ∈ plus
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
        · exact Finset.mem_union_right _ (hcover t ht he hb hp)
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le (s := earlier) (t := best)
  have h₃ := Finset.card_union_le (s := earlier ∪ best) (t := plus)
  have h₄ := Finset.card_union_le (s := (earlier ∪ best) ∪ plus) (t := good)
  omega

/-- The missed threshold forces at least d-q best goods on one side.
Charging both sets of best-using triples against one pool leaves at
most q for the other side (Lemma 5). -/
theorem scarce_best (small here there : Finset T)
    (lo best : Finset G) (xPartner dPartner : T → Option G) (d q : ℕ)
    (hsmall : lo.card + d ≤ small.card + q) (hbest : best.card = d)
    (hdis : Disjoint here there)
    (hx : ∀ t ∈ small, t ∉ here → ∃ x ∈ lo, xPartner t = some x)
    (hd : ∀ t ∈ here ∪ there, ∃ g ∈ best, dPartner t = some g)
    (hX : ∀ t u g, xPartner t = some g → xPartner u = some g → t = u)
    (hD : ∀ t u g, dPartner t = some g → dPartner u = some g → t = u) :
    there.card ≤ q := by
  have hnot := charge_count (small \ here) lo xPartner
    (fun t ht => hx t (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp ht).2) hX
  have he : small ⊆ (small \ here) ∪ here := by
    intro t ht
    by_cases hm : t ∈ here
    · exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht,hm⟩)
  have h₁ := Finset.card_le_card he
  have h₂ := Finset.card_union_le (s := small \ here) (t := here)
  have hpool := charge_count (here ∪ there) best dPartner hd hD
  rw [Finset.card_union_of_disjoint hdis,hbest] at hpool
  omega

/-- Exclude earlier partners and best goods from the first prefix.
The survivors have the current plus partners. In the second prefix
also exclude current plus goods; its survivors have current minus
partners. The cardinal lower bounds are the manuscript's d-q. -/
theorem two_prefix_counts (first second early best plus usePlus useMinus : Finset T)
    (oldGoods bestGoods plusGoods : Finset G) (xPartner dPartner : T → Option G)
    (d q₁ q₂ : ℕ)
    (hfirst : oldGoods.card+d ≤ first.card+q₁)
    (hsecond : oldGoods.card+2*d ≤ second.card+q₁)
    (hbest : bestGoods.card ≤ q₂) (hplus : plusGoods.card = d)
    (he : ∀ t ∈ early, ∃ g ∈ oldGoods, xPartner t = some g)
    (hb : ∀ t ∈ best, ∃ g ∈ bestGoods, dPartner t = some g)
    (hp : ∀ t ∈ plus, ∃ g ∈ plusGoods, xPartner t = some g)
    (hX : ∀ t u g, xPartner t = some g → xPartner u = some g → t = u)
    (hD : ∀ t u g, dPartner t = some g → dPartner u = some g → t = u)
    (h₁ : ∀ t ∈ first, t ∉ early → t ∉ best → t ∈ usePlus)
    (h₂ : ∀ t ∈ second, t ∉ early → t ∉ best → t ∉ plus → t ∈ useMinus) :
    d-(q₁+q₂) ≤ usePlus.card ∧ d-(q₁+q₂) ≤ useMinus.card := by
  have he' := charge_count early oldGoods xPartner he hX
  have hb' := charge_count best bestGoods dPartner hb hD
  have hp' := charge_count plus plusGoods xPartner hp hX
  have hf := exclusions first early best ∅ usePlus (fun t ht hte htb _ => h₁ t ht hte htb)
  have hs := exclusions second early best plus useMinus h₂
  rw [Finset.card_empty,add_zero] at hf
  omega

/-- The preferred goods charged by Y-triples cannot also be charged by
W-triples on the other side. -/
theorem third_count (Y otherW allW ownW : Finset T) (preferred : Finset G)
    (P : T → Option G) (J U w : ℕ)
    (hy : U ≤ Y.card) (hj : preferred.card = J) (hw : J ≤ allW.card+w)
    (hboth : allW ⊆ ownW ∪ otherW) (hdis : Disjoint Y otherW)
    (huse : ∀ t ∈ Y ∪ otherW, ∃ g ∈ preferred, P t = some g)
    (hn : ∀ t u g, P t = some g → P u = some g → t = u) :
    U-w ≤ ownW.card := by
  have hp := charge_count (Y ∪ otherW) preferred P huse hn
  rw [Finset.card_union_of_disjoint hdis,hj] at hp
  have hsub := Finset.card_le_card hboth
  have hle := Finset.card_union_le (s := ownW) (t := otherW)
  omega

/-- Prefix counts add across indices because the charged role uniquely
determines the index and sign of a triple. -/
theorem sum_index_counts {I : Type*} [DecidableEq I]
    (indices : Finset I) (picked : I → Finset T) (counted : Finset T) (mark : T → I)
    (hsub : ∀ i ∈ indices, picked i ⊆ counted)
    (hmark : ∀ i ∈ indices, ∀ t ∈ picked i, mark t = i) :
    (∑ i ∈ indices, (picked i).card) ≤ counted.card := by
  classical
  have hd : (↑indices : Set I).PairwiseDisjoint picked := by
    intro i hi j hj h
    apply Finset.disjoint_left.mpr
    intro t hti htj
    exact h ((hmark i hi t hti).symm.trans (hmark j hj t htj))
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp ht
  exact hsub i hi hm

end MMS.PrefixCounts
