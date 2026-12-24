import Saf.ComponentPresentation

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {G : Type*} [Group G] [Fintype G]
  {N p d S : ℕ} [Fact p.Prime]

abbrev RepresentativeVertices (i : ComponentClass N G) := (componentRepresentative i).val.vertices
abbrev RepresentativeArcs (i : ComponentClass N G) := (componentRepresentative i).val.arcs

noncomputable instance (i : ComponentClass N G) : Fintype (RepresentativeVertices i) :=
  Fintype.ofFinite _
noncomputable instance (i : ComponentClass N G) : Fintype (RepresentativeArcs i) :=
  Fintype.ofFinite _

noncomputable def repDegree (i : ComponentClass N G) : ℕ :=
  Fintype.card (RepresentativeArcs i)

noncomputable def repUnit (i : ComponentClass N G) : ZMod p :=
  (-(Fintype.card G : ZMod p))^Fintype.card (RepresentativeVertices i)

noncomputable def repPolynomial (i : ComponentClass N G) : MvPolynomial (RowType (p-1) G) (ZMod p) :=
  componentPolynomial (componentRepresentative i).val.digraph (p-1) p

noncomputable def renumberedRep (coord : RowType (p-1) G ≃ Fin d) (i : ComponentClass N G) :
    MvPolynomial (Fin d) (ZMod p) :=
  MvPolynomial.rename coord (repPolynomial i)

theorem representative_degree_spec (i : ComponentClass N G) :
    0<repDegree i ∧ repDegree i≤N.choose 2 := by
  refine ⟨Fintype.card_pos_iff.mpr (componentRepresentative i).property.2,?_⟩
  rw [repDegree,← Nat.card_eq_fintype_card]
  exact (componentRepresentative i).val.arc_count_le

theorem representative_unit_ne_zero (hq : Fintype.card G<p) (i : ComponentClass N G) :
    (repUnit (p := p) i)≠0 := by
  have hg : (Fintype.card G : ZMod p)≠0 := by
    intro h
    have hVal := congrArg ZMod.val h
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hq,ZMod.val_zero] at hVal
    exact (Fintype.card_pos_iff.mpr (inferInstance : Nonempty G)).ne' hVal
  exact pow_ne_zero _ (neg_ne_zero.mpr hg)

theorem renumberedRep_eval (coord : RowType (p-1) G ≃ Fin d)
    (w : Fin d → Fin S) (i : ComponentClass N G) :
    rowEval w (renumberedRep coord i) =
      rowSpecialization (componentRepresentative i).val.digraph (ZMod p) (fun a => (w (coord a)).val) := by
  have he : (rowEval (p := p) w).comp (MvPolynomial.rename coord).toRingHom =
      MvPolynomial.eval₂Hom Polynomial.C (fun a : RowType (p-1) G => Polynomial.X^(w (coord a)).val) := by
    ext a <;> simp [rowEval]
  rw [← row_specialization_eval]
  exact DFunLike.congr_fun he (repPolynomial i)

theorem renumberedRep_homogeneous (coord : RowType (p-1) G ≃ Fin d)
    (i : ComponentClass N G) (s : Fin d →₀ ℕ) (hs : s ∈ (renumberedRep coord i).support) :
    (∑ j, s j)=repDegree i := by
  classical
  letI : Fintype (RowType (p-1) G) := Fintype.ofFinite _
  let P := repPolynomial (p := p) i
  have hn := MvPolynomial.mem_support_iff.mp hs
  change MvPolynomial.coeff s (MvPolynomial.rename coord P)≠0 at hn
  rw [P.as_sum,map_sum,MvPolynomial.coeff_sum] at hn
  obtain ⟨a,ha,he⟩ : ∃ a ∈ P.support, Finsupp.mapDomain coord a=s := by
    by_contra h
    push_neg at h
    apply hn
    exact Finset.sum_eq_zero (fun a ha => by
      rw [MvPolynomial.rename_monomial]
      simp [MvPolynomial.coeff_monomial,h a ha,Ne.symm (h a ha)])
  rw [← he]
  have hSum : (∑ j : Fin d, (Finsupp.mapDomain coord a) j)=∑ k : RowType (p-1) G, a k := by
    symm
    refine Fintype.sum_equiv coord _ _ (fun k => ?_)
    exact (Finsupp.mapDomain_apply coord.injective a k).symm
  rw [hSum]
  exact componentPolynomial_homogeneous (componentRepresentative i).val.digraph (p-1) p a ha

/-- The actual connected switching representatives give the
independent polynomials used by the product-separation trials,
after relabelling the row-and-gain variables for finite sampling. -/
theorem renumberedRep_independent [Fintype (ComponentClass N G)]
    (coord : RowType (p-1) G ≃ Fin d) (hN : N<p) (hG : Fintype.card G<p)
    (a : ComponentClass N G → ZMod p)
    (h : (∑ i, a i • renumberedRep coord i)=0) : ∀ i, a i=0 := by
  classical
  have hr (i : ComponentClass N G) :
      MvPolynomial.rename coord.symm (renumberedRep coord i)=repPolynomial i := by
    unfold renumberedRep
    rw [MvPolynomial.rename_rename]
    simp
  have h' := congrArg (MvPolynomial.rename (R := ZMod p) coord.symm) h
  rw [map_sum,map_zero] at h'
  simp only [map_smul,hr] at h'
  have hV (i : ComponentClass N G) : Fintype.card (RepresentativeVertices i)≤N := by
    rw [← Nat.card_eq_fintype_card]
    simp [RepresentativeVertices,NumberedPresentation.vertices]
    exact (componentRepresentative i).val.order.isLt
  apply componentPolynomials_independent (fun i => (componentRepresentative i).val.digraph)
    (p-1) p (Fact.out : p.Prime) hG (fun i => (hV i).trans_lt hN)
    (fun i => ?_) (fun i => (componentRepresentative i).val.simple) (fun i => ?_) (fun i j hij => ?_) a h'
  · let P := (componentRepresentative i).val
    let hasArc (x : P.vertices) := ∃ e, P.digraph.tail e=x ∨ P.digraph.head e=x
    have ht : Ties P.digraph Set.univ hasArc := fun e _ =>
      propext ⟨fun _ => ⟨e,Or.inr rfl⟩,fun _ => ⟨e,Or.inl rfl⟩⟩
    obtain ⟨e⟩ := (componentRepresentative i).property.2
    intro x
    exact ht.component_constant ((componentRepresentative i).property.1 (P.digraph.tail e) x) ▸
      (show hasArc (P.digraph.tail e) from ⟨e,Or.inl rfl⟩)
  · exact topological_row_encoding (componentRepresentative i).val.ranked (p-1)
      (by have := (hV i).trans_lt hN; omega)
  · rintro ⟨φ,ψ,η,hη⟩
    exact component_representatives_inequivalent i j hij
      ⟨⟨φ,ψ,η,fun e => (hη e).1,fun e => (hη e).2.1,fun e => (hη e).2.2⟩⟩

end Saf.Scalar
