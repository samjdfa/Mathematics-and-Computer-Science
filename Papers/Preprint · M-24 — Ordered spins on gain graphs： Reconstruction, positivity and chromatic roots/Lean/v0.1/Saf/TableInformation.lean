import Saf.TableReconstruction

open scoped BigOperators
open Polynomial

namespace Saf

universe u
variable {V W E F G : Type u} [Group G] [Fintype G]
  [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

def SameReducedTable (D : RankedDigraph V E G) (D' : RankedDigraph W F G) : Prop :=
  ∀ (s : Types (jointType D D') (jointAction D D')) (j : ℕ),
    ∑ i ∈ Finset.univ.filter (fun i => Quotient.mk
      (typeSetoid (jointType D D') (jointAction D D')) i = s ∧ jointOmissions D D' i = j),
      jointLevelPolynomial D D' i = 0

theorem SameReducedTable.values {D : RankedDigraph V E G} {D' : RankedDigraph W F G}
    (h : SameReducedTable D D') (ℓ : ℕ)
    (s : Types (jointType D D') (jointAction D D')) (j : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i => Quotient.mk
      (typeSetoid (jointType D D') (jointAction D D')) i = s ∧ jointOmissions D D' i = j),
      jointWeight D D' ℓ i = 0 := by
  have hv := congrArg (fun p : ℚ[X] => p.eval (ℓ:ℚ)) (h s j)
  simp only [eval_finset_sum,eval_zero] at hv
  exact (Finset.sum_congr rfl (fun i _ => by
    cases i <;> simp [jointLevelPolynomial,jointWeight,levelPolynomial_nat])).symm.trans hv

theorem SameReducedTable.vertex_count {D : RankedDigraph V E G} {D' : RankedDigraph W F G}
    (h : SameReducedTable D D') : Fintype.card V = Fintype.card W := by
  classical
  let i : Joint D D' := .inl ⟨∅,by intro e he; exact (Finset.notMem_empty e he).elim⟩
  let s := Quotient.mk (typeSetoid (jointType D D') (jointAction D D')) i
  let j := jointOmissions D D' i
  let S := Finset.univ.filter (fun a => Quotient.mk (typeSetoid (jointType D D')
    (jointAction D D')) a = s ∧ jointOmissions D D' a = j)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩
  have hval (a : Joint D D') :
      jointWeight D D' 1 a = a.elim (fun _ => (1:ℚ)) (fun _ => -1) := by
    have hOne {X Y : Type u} [Fintype X] (D : GainDigraph X Y G) (S : Set Y) :
        (levelCount D S 1 : ℚ) = 1 := by
      simpa using (levelPolynomial_nat D S 1).symm.trans (levelPolynomial_one D S)
    cases a <;> simp [jointWeight,hOne]
  have hS : ∃ C : {C : Finset F // Reduced D'.digraph (↑C)}, Sum.inr C ∈ S := by
    by_contra H
    have hAll (a : Joint D D') (ha : a ∈ S) : jointWeight D D' 1 a = 1 := by
      cases a with
      | inl a => exact hval _
      | inr C => exact (H ⟨C,ha⟩).elim
    have hsum : (∑ a ∈ S, jointWeight D D' 1 a) = S.card := by
      rw [show (∑ a ∈ S, jointWeight D D' 1 a) = ∑ _a ∈ S, (1:ℚ) from
        Finset.sum_congr rfl hAll]
      simp
    have hz : (∑ a ∈ S, jointWeight D D' 1 a) = 0 := h.values 1 s j
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨i,hi⟩
    rw [hsum] at hz
    exact (Nat.ne_of_gt hp) (by exact_mod_cast hz)
  obtain ⟨C,hC⟩ := hS
  have ht : Nonempty (SpinIso (jointAction D D' (.inr C)) (jointAction D D' i)) :=
    Quotient.exact (Finset.mem_filter.mp hC).2.1
  obtain ⟨f⟩ := ht
  exact (Fintype.card_congr (baseVertexEquiv f)).symm

/-- The common-weight table is exactly the information in the weak
right profiles. Positive levels, one copy and one position and the
bounded free targets suffice to recover it. -/
theorem table_information (D : RankedDigraph V E G) (D' : RankedDigraph W F G)
    (hs : ∀ e f, D.digraph.tail e = D.digraph.tail f → D.digraph.head e = D.digraph.head f → e = f)
    (hs' : ∀ e f, D'.digraph.tail e = D'.digraph.tail f → D'.digraph.head e = D'.digraph.head f → e = f)
    (N : ℕ) (hV : Fintype.card V ≤ N) (hW : Fintype.card W ≤ N) :
    SameReducedTable D D' ↔
      ∀ ℓ : ℕ, 0 < ℓ → ∀ (T : Type u) [Fintype T] [PartialOrder T] [DecidableLE T]
        (A : RightAction G T), Free A → Nat.card (Orbits A) ≤ N → ∀ t : ℚ,
          refined A D.digraph false ℓ 1 1 t 1 = refined A D'.digraph false ℓ 1 1 t 1 := by
  constructor
  · intro H ℓ _ T _ _ _ A _ _ t
    exact table_determines_weak D D' hs hs' ℓ 1 1 t A (H.values ℓ)
  · exact recover_level_polynomials D D' hs hs' N hV hW

theorem SameReducedTable.all_comparisons {D : RankedDigraph V E G} {D' : RankedDigraph W F G}
    (h : SameReducedTable D D')
    (hs : ∀ e f, D.digraph.tail e = D.digraph.tail f → D.digraph.head e = D.digraph.head f → e = f)
    (hs' : ∀ e f, D'.digraph.tail e = D'.digraph.tail f → D'.digraph.head e = D'.digraph.head f → e = f)
    {Q : Type u} [Fintype Q] [PartialOrder Q] [DecidableLE Q]
    (A : RightAction G Q) (strict : Bool) (ℓ k m : ℕ) (t : ℚ) :
    refined A D.digraph strict ℓ k m t 1 = refined A D'.digraph strict ℓ k m t 1 := by
  have hW (m : ℕ) := table_determines_weak D D' hs hs' ℓ k m t A (h.values ℓ)
  cases strict
  · exact hW m
  · exact weak_positions_determine_strict A D D' h.vertex_count ℓ k t 1 (fun m _ => hW m) m

end Saf
