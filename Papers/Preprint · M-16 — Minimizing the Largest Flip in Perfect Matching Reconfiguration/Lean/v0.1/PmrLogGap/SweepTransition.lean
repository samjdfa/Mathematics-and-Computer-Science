import PmrLogGap.SweepRecords
import PmrLogGap.SweepGuarantee
import PmrLogGap.SweepSuffixGuesses

open scoped BigOperators

namespace PmrLogGap.Boundary

variable {E V : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]

theorem disagreement_split (l : E → V) (W D : Finset V) (M N : Finset E) :
    (disagreement l W M N).card =
      (disagreement l (W ∩ D) M N).card + (disagreement l (W \ D) M N).card := by
  classical
  have hu : disagreement l W M N =
      disagreement l (W ∩ D) M N ∪ disagreement l (W \ D) M N := by
    ext x
    simp only [disagreement,Finset.mem_union,Finset.mem_filter,
      Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hd : Disjoint (disagreement l (W ∩ D) M N) (disagreement l (W \ D) M N) :=
    Finset.disjoint_left.mpr (fun _ ha hb =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2)
  rw [hu,Finset.card_union_of_disjoint hd]

theorem disagreement_congr_on (l r : E → V) (W : Finset V) (M N M' N' : Finset E)
    (hM : ∀ x∈W, incident l r M x=incident l r M' x)
    (hN : ∀ x∈W, incident l r N x=incident l r N' x) :
    disagreement l W M N=disagreement l W M' N' := by
  classical
  have edge_congr {A B : Finset E} {x : V} {e : E} (he : l e=x)
      (h : incident l r A x=incident l r B x) : e∈A ↔ e∈B := by
    have hh : e∈incident l r A x ↔ e∈incident l r B x := by rw [h]
    simpa [incident,Touches,he] using hh
  ext x
  simp only [disagreement,Finset.mem_filter]
  apply and_congr_right
  intro hx
  constructor <;> rintro ⟨e,he,h⟩ <;> obtain ⟨hyes,hno⟩ := Finset.mem_sdiff.mp he
  · exact ⟨e,Finset.mem_sdiff.mpr ⟨(edge_congr h (hN x hx)).mp hyes,
      fun ha => hno ((edge_congr h (hM x hx)).mpr ha)⟩,h⟩
  · exact ⟨e,Finset.mem_sdiff.mpr ⟨(edge_congr h (hN x hx)).mpr hyes,
      fun ha => hno ((edge_congr h (hM x hx)).mp ha)⟩,h⟩

/-- The exact recorded prefix of a completion incurs its cost on
the prefix, including at the left endpoints of crossing edges. -/
theorem prefix_disagreement (l r : E → V) (P W : Finset V) (M N : Finset E) :
    disagreement l (W∩P) (prefixEdges l r P M) (prefixEdges l r P N) =
      disagreement l (W∩P) M N := by
  classical
  have eq_at (A : Finset E) (x : V) (hx : x∈P) :
      incident l r (prefixEdges l r P A) x=incident l r A x := by
    ext e
    simp only [incident,prefixEdges,Finset.mem_filter]
    constructor
    · exact fun ⟨⟨he,_⟩,ht⟩ => ⟨he,ht⟩
    · rintro ⟨he,ht⟩
      exact ⟨⟨he,ht.elim (fun hh => Or.inl (hh.symm ▸ hx))
        (fun hh => Or.inr (hh.symm ▸ hx))⟩,ht⟩
  exact disagreement_congr_on l r _ _ _ _ _
    (fun x hx => eq_at M x (Finset.mem_inter.mp hx).2)
    (fun x hx => eq_at N x (Finset.mem_inter.mp hx).2)

/-- Cost of a correctly guessed transition after extending its
recursive answer over the original suffix. The block and its
complement use separate cost arguments. -/
theorem extended_transition_cost (l r : E → V) (W D : Finset V) (hD : D⊆W)
    (M N X Y : Finset E) (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (ε : ℚ) (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (hX : CoversExactly l r dM X) (hY : CoversExactly l r dN Y)
    (hLocal : ((disagreement l D X Y).card:ℚ) ≤ (disagreement l D M N).card+ε)
    (hXrest : ∀ e∈X, l e∈W \ D → e∈M∪N)
    (hYrest : ∀ e∈Y, l e∈W \ D → e∈M∪N)
    (hShore : ∀ x∈W, ∀ e, r e≠x) (hCharge : ∀ x∈W, ¬ dN x) :
    ((disagreement l W X Y).card:ℚ) ≤ (disagreement l W M N).card+ε := by
  classical
  have hSub := disagreement_union_restriction l r (W \ D) M N X Y dM dN
    hM hN hX hY hXrest hYrest
    (fun x hx => hShore x (Finset.mem_sdiff.mp hx).1)
    (fun x hx => hCharge x (Finset.mem_sdiff.mp hx).1)
  have hRest : ((disagreement l (W \ D) X Y).card:ℚ) ≤ (disagreement l (W \ D) M N).card := by
    exact_mod_cast Finset.card_le_card hSub
  rw [disagreement_split l W D X Y,disagreement_split l W D M N,Finset.inter_eq_right.mpr hD,
    Nat.cast_add,Nat.cast_add]
  linarith

/-- A nonempty generated state has a cheapest record for its
cost on the charged prefix. -/
theorem cheapest_generated_record (l : E → V) (U W : Finset V)
    (generated : Finset E → Finset E → Prop)
    (X Y : Finset E) (h : generated X Y) :
    ∃ m n, generated m n ∧ ∀ a b, generated a b →
      (disagreement l (W∩U) m n).card ≤ (disagreement l (W∩U) a b).card := by
  classical
  let achievable (k : ℕ) := ∃ a b, generated a b ∧ (disagreement l (W∩U) a b).card=k
  have hex : ∃ k, achievable k := ⟨_,X,Y,h,rfl⟩
  obtain ⟨m,n,hm,hc⟩ := Nat.find_spec hex
  exact ⟨m,n,hm,fun a b hab => hc.symm ▸ Nat.find_min' hex ⟨a,b,hab,rfl⟩⟩

/-- The transition yields a feasible completion with a stored
record in its actual new state. The stored prefix may differ
from the original prefix in either matching. -/
theorem store_extended_transition (l r : E → V) (U W D : Finset V) (hD : D⊆W)
    (M N X Y : Finset E) (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (ε : ℚ) (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (hX : CoversExactly l r dM X) (hY : CoversExactly l r dN Y)
    (hLocal : ((disagreement l D X Y).card:ℚ) ≤ (disagreement l D M N).card+ε)
    (hXrest : ∀ e∈X, l e∈W \ D → e∈M∪N)
    (hYrest : ∀ e∈Y, l e∈W \ D → e∈M∪N)
    (hShore : ∀ x∈W, ∀ e, r e≠x) (hCharge : ∀ x∈W, ¬ dN x)
    (generated : Finset E → Finset E → Prop)
    (hGenerated : generated (prefixEdges l r U X) (prefixEdges l r U Y))
    (hRecord : ∀ m n, generated m n →
      PrefixMatching l r U dM m ∧ PrefixMatching l r U dN n ∧
      crossingEdges l r U m=crossingEdges l r U X ∧
      crossingEdges l r U n=crossingEdges l r U Y) :
    ∃ m n X' Y', generated m n ∧
      (∀ a b, generated a b →
        (disagreement l (W∩U) m n).card ≤ (disagreement l (W∩U) a b).card) ∧
      CoversExactly l r dM X' ∧ CoversExactly l r dN Y' ∧
      prefixEdges l r U X'=m ∧ prefixEdges l r U Y'=n ∧
      ((disagreement l W X' Y').card:ℚ) ≤ (disagreement l W M N).card+ε := by
  classical
  obtain ⟨m,n,hm,hmin⟩ := cheapest_generated_record l U W generated _ _ hGenerated
  obtain ⟨hmR,hnR,hmC,hnC⟩ := hRecord m n hm
  have hCost := hmin _ _ hGenerated
  rw [prefix_disagreement l r U W X Y] at hCost
  obtain ⟨hX',hY',hm',hn',hle⟩ :=
    cheaper_prefix_record l r U W X Y m n dM dN hX hY hmR hnR hmC hnC hCost
  refine ⟨m,n,_,_,hm,hmin,hX',hY',hm',hn',?_⟩
  have hle' : ((disagreement l W (replacePrefix l r U m X) (replacePrefix l r U n Y)).card:ℚ)
      ≤ (disagreement l W X Y).card := by exact_mod_cast hle
  exact hle'.trans (extended_transition_cost l r W D hD M N X Y dM dN ε
    hM hN hX hY hLocal hXrest hYrest hShore hCharge)

end PmrLogGap.Boundary
