import Saf.ScalarWidth

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {V E G : Type*} [Group G] [Fintype G] [Fintype V] [Fintype E]

theorem component_vertex_nonempty (D : GainDigraph V E G) (c : Components D Set.univ) :
    Nonempty (ComponentVertex D c) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep c
  exact ⟨⟨x,rfl⟩⟩

theorem component_connected (D : GainDigraph V E G) (c : Components D Set.univ) :
    Connected (componentDigraph D c) := by
  intro x y
  have hCast : (componentSetoid D Set.univ).r x.val y.val := Quotient.exact
    (x.property.trans y.property.symm)
  have liftPath {a b : V} (h : Relation.EqvGen (selectedEdge D Set.univ) a b) :
      ∀ ha : (Quotient.mk _ a : Components D Set.univ)=c,
      ∀ hb : (Quotient.mk _ b : Components D Set.univ)=c,
        (componentSetoid (componentDigraph D c) Set.univ).r ⟨a,ha⟩ ⟨b,hb⟩ := by
    induction h with
    | rel a b h =>
      intro ha hb
      obtain ⟨e,_,rfl,rfl⟩ := h
      exact .rel _ _ ⟨⟨e,ha⟩,Set.mem_univ _,rfl,rfl⟩
    | refl a =>
      intro ha hb
      exact .refl _
    | symm a b h ih =>
      intro ha hb
      exact .symm _ _ (ih hb ha)
    | trans a b d h₁ h₂ ih₁ ih₂ =>
      intro ha hd
      have hb : (Quotient.mk _ b : Components D Set.univ)=c :=
        (Quotient.sound h₁).symm.trans ha
      exact .trans _ _ _ (ih₁ ha hb) (ih₂ hb hd)
  exact liftPath hCast x.property y.property

def componentRanked (D : RankedDigraph V E G) (c : Components D.digraph Set.univ) :
    RankedDigraph (ComponentVertex D.digraph c) (ComponentArc D.digraph c) G where
  digraph := componentDigraph D.digraph c
  rank := D.rank ∘ Subtype.val
  increases e := D.increases e.val

theorem component_no_isolates (D : GainDigraph V E G) (c : Components D Set.univ)
    (hE : Nonempty (ComponentArc D c)) : RowEncoding.NoIsolates (componentDigraph D c) := by
  let C := componentDigraph D c
  let hasArc (x : ComponentVertex D c) := ∃ e, C.tail e=x ∨ C.head e=x
  have hT : Ties C Set.univ hasArc := fun e _ =>
    propext ⟨fun _ => ⟨e,Or.inr rfl⟩,fun _ => ⟨e,Or.inl rfl⟩⟩
  obtain ⟨e⟩ := hE
  intro x
  have h := hT.component_constant (component_connected D c (C.tail e) x)
  exact h ▸ (show hasArc (C.tail e) from ⟨e,Or.inl rfl⟩)

private theorem connected_empty_arcs_singleton {U F : Type*} [Nonempty U] [IsEmpty F]
    (D : GainDigraph U F G) (hD : Connected D) : Subsingleton U := by
  constructor
  intro x y
  have h := hD x y
  change Relation.EqvGen (selectedEdge D Set.univ) x y at h
  induction h with
  | rel _ _ h =>
    obtain ⟨e,_,_,_⟩ := h
    exact isEmptyElim e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem isolated_component_vertex_card (D : GainDigraph V E G) (c : Components D Set.univ)
    (h : IsEmpty (ComponentArc D c)) :
    Nat.card (ComponentVertex D c)=1 := by
  letI := h
  letI := component_vertex_nonempty D c
  letI := connected_empty_arcs_singleton (componentDigraph D c) (component_connected D c)
  exact Nat.card_eq_one_iff_unique.mpr (uniqueOfSubsingleton (Classical.choice inferInstance))

/-- Every monomial in the actual component polynomial has the
degree given by the actual number of arcs, including repeated
uses of the same row-and-gain type. -/
theorem componentPolynomial_homogeneous (D : GainDigraph V E G) (L p : ℕ) :
    letI : Fintype (RowType L G) := Fintype.ofFinite _
    ∀ s ∈ (componentPolynomial D L p).support, (∑ a, s a)=Fintype.card E := by
  classical
  letI : Fintype (RowType L G) := Fintype.ofFinite _
  intro s hs
  have hN := MvPolynomial.mem_support_iff.mp hs
  rw [componentPolynomial,MvPolynomial.coeff_sum] at hN
  obtain ⟨f,hf⟩ : ∃ f : RowEncoding D L, f.monomial=s := by
    by_contra h
    push_neg at h
    apply hN
    exact Finset.sum_eq_zero (fun f _ => by simp [MvPolynomial.coeff_monomial,h f,Ne.symm (h f)])
  subst s
  simp only [RowEncoding.monomial,Finsupp.finset_sum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

/-- The extra block turns each connected nontrivial factor into
its stated unit times its normalized trial polynomial. -/
theorem connected_normalized_factor (D : RankedDigraph V E G) (p : ℕ) [Fact p.Prime]
    [Nonempty V] (hpV : Fintype.card V<p) (hpG : Fintype.card G<p)
    (hC : Connected D.digraph) (r S : ℕ)
    (w : Fin r → RowType (p-1) G → ℕ) :
    let u (j : Option (Fin r)) (a : RowType (p-1) G) :=
      match j with
      | none => 0
      | some i => (r+i.val)*S+w i a
    letI : DecidableLE (TrialBase (Option (Fin r)) (p-1) G) := Classical.decRel _
    let a : ZMod p := (-(Fintype.card G : ZMod p))^Fintype.card V
    scalarPolynomial D.digraph trialAction (ZMod p) (trialWeight u) =
      Polynomial.C a * (1+∑ j : Fin r,
        Polynomial.X^(Fintype.card E*(r+j.val)*S) *
          (Polynomial.C a⁻¹ * rowSpecialization D.digraph (ZMod p) (w j))) := by
  classical
  intro u inst a
  letI := inst
  rw [connected_scalar_trials D.digraph (ZMod p) hC u,Fintype.sum_option]
  have hExtra : rowSpecialization D.digraph (ZMod p) (u none) = Polynomial.C a :=
    extra_block_specialization D p (Fact.out : p.Prime) hpV hpG
  rw [hExtra,mul_add,mul_one,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show u (some j)=fun s => (r+j.val)*S+w j s from rfl,row_trial_shift]
  rw [show Fintype.card E*((r+j.val)*S)=Fintype.card E*(r+j.val)*S by ring]
  have ha : a≠0 := (extra_block_value D p (Fact.out : p.Prime) hpV hpG).2
  calc
    _ = (Polynomial.C a*Polynomial.C a⁻¹) *
        (Polynomial.X^(Fintype.card E*(r+j.val)*S)*rowSpecialization D.digraph (ZMod p) (w j)) := by
      rw [← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
    _ = _ := by ring

end Saf.Scalar
