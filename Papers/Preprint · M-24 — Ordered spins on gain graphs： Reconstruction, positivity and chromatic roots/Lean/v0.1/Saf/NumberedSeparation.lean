import Saf.ScalarProductFormula

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {G : Type*} [Group G] [Fintype G] {N p d S : ℕ} [Fact p.Prime]

noncomputable instance (P : NumberedPresentation N G) : Fintype P.vertices := Fintype.ofFinite _
noncomputable instance (P : NumberedPresentation N G) : Fintype P.arcs := Fintype.ofFinite _

theorem NumberedPresentation.vertex_count_le (P : NumberedPresentation N G) :
    Fintype.card P.vertices≤N := by
  have h := P.order.isLt
  simpa [← Nat.card_eq_fintype_card,NumberedPresentation.vertices] using h

noncomputable def NumberedPresentation.componentList (P : NumberedPresentation N G) :
    List (ComponentClass N G) :=
  componentPresentation P.ranked N P.vertex_count_le P.simple

noncomputable def NumberedPresentation.trialProductFor (P : NumberedPresentation N G)
    (coord : RowType (p-1) G ≃ Fin d) (r : ℕ) (hS : 0<S) (w : Fin r → Fin d → Fin S) :
    (ZMod p)[X] :=
  trialProduct r (normalizedTrialTerm (renumberedRep coord) repDegree repUnit r (extendTrials S hS w))
    P.componentList

/-- The simultaneous probability estimate on the actual finite
family of presentations, with their original component counts. -/
theorem numbered_trial_collisions (coord : RowType (p-1) G ≃ Fin d)
    (r λ : ℕ) (hR : 0<r) (hS : 0<S) (hN : N<p) (hG : Fintype.card G<p)
    (hArc : N.choose 2≤r) (hGrid : 2*N.choose 2≤S)
    (hSlack : 2^λ*(N*(Fintype.card G+1)^(N.choose 2))^2≤2^r) :
    2^λ * Nat.card {w : Fin r → Fin d → Fin S //
      ∃ P Q : NumberedPresentation N G, ¬ P.componentList.Perm Q.componentList ∧
        P.trialProductFor coord r hS w=Q.trialProductFor coord r hS w} ≤ (S^d)^r := by
  classical
  letI : Fintype (ComponentClass N G) := Fintype.ofFinite _
  have hDegree (i : ComponentClass N G) : 0<repDegree i ∧ repDegree i≤r ∧ 2*repDegree i≤S := by
    obtain ⟨hPos,hle⟩ := representative_degree_spec i
    exact ⟨hPos,hle.trans hArc,(Nat.mul_le_mul_left _ hle).trans hGrid⟩
  exact normalized_trial_separation (renumberedRep coord) repDegree repUnit r λ
    (N*(Fintype.card G+1)^(N.choose 2)) hR hS (numbered_presentation_count N).le hSlack
    hDegree (renumberedRep_homogeneous coord) (renumberedRep_independent coord hN hG)
    (representative_unit_ne_zero hG) (NumberedPresentation.componentList (N := N) (G := G))
    (fun P i => componentPresentation_count_lt P.ranked N p P.vertex_count_le P.simple
      (P.vertex_count_le.trans_lt hN) i)

theorem numbered_trials_exist (coord : RowType (p-1) G ≃ Fin d)
    (r λ : ℕ) (hR : 0<r) (hS : 0<S) (hλ : 0<λ) (hN : N<p) (hG : Fintype.card G<p)
    (hArc : N.choose 2≤r) (hGrid : 2*N.choose 2≤S)
    (hSlack : 2^λ*(N*(Fintype.card G+1)^(N.choose 2))^2≤2^r) :
    ∃ w : Fin r → Fin d → Fin S, ∀ P Q : NumberedPresentation N G,
      P.trialProductFor coord r hS w=Q.trialProductFor coord r hS w →
      P.componentList.Perm Q.componentList := by
  classical
  letI : Fintype (ComponentClass N G) := Fintype.ofFinite _
  have hDegree (i : ComponentClass N G) : 0<repDegree i ∧ repDegree i≤r ∧ 2*repDegree i≤S := by
    obtain ⟨hPos,hle⟩ := representative_degree_spec i
    exact ⟨hPos,hle.trans hArc,(Nat.mul_le_mul_left _ hle).trans hGrid⟩
  exact separating_trial_sample (renumberedRep coord) repDegree repUnit r λ
    (N*(Fintype.card G+1)^(N.choose 2)) hR hS hλ (numbered_presentation_count N).le hSlack
    hDegree (renumberedRep_homogeneous coord) (renumberedRep_independent coord hN hG)
    (representative_unit_ne_zero hG) (NumberedPresentation.componentList (N := N) (G := G))
    (fun P i => componentPresentation_count_lt P.ranked N p P.vertex_count_le P.simple
      (P.vertex_count_le.trans_lt hN) i)

theorem trial_base_unit (r t : ℕ) (ht : r+1=2^t) (hp : 2<p) (hq : Fintype.card G<p) :
    (Fintype.card (TrialBase (Option (Fin r)) (p-1) G) : ZMod p)≠0 := by
  have hNat (a : ℕ) (ha : 0<a) (hap : a<p) : (a : ZMod p)≠0 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hap,ZMod.val_zero] at hh
    omega
  have hTwo : (2:ZMod p)≠0 := by exact_mod_cast (hNat 2 (by omega) hp)
  have hL : ((p-1:ℕ):ZMod p)≠0 := hNat _ (by omega) (by omega)
  have hG : (Fintype.card G : ZMod p)≠0 :=
    hNat _ (Fintype.card_pos_iff.mpr (inferInstance : Nonempty G)) hq
  rw [trial_base_card]
  simp only [Fintype.card_option,Fintype.card_fin,ht,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hTwo) hL) hG

theorem normalized_trialProduct_constant {I : Type*}
    (P : I → MvPolynomial (Fin d) (ZMod p)) (deg : I → ℕ) (a : I → ZMod p)
    (r : ℕ) (hR : 0<r) (hS : 0<S) (hD : ∀ i, 0<deg i)
    (w : ℕ → Fin d → Fin S) (L : List I) :
    (trialProduct r (normalizedTrialTerm P deg a r w) L).coeff 0=1 := by
  have hF (i : I) : (trialSeries r (normalizedTrialTerm P deg a r w) i).coeff 0=0 := by
    unfold trialSeries
    rw [finset_sum_coeff]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hPos : 0<deg i*(r+j)*S := by positivity
    exact startsAt_X_pow_mul (normalizedRow P a (w j) i) _ 0 hPos
  induction L with
  | nil => simp [trialProduct]
  | cons i L ih =>
    rw [trialProduct,List.map_cons,List.prod_cons]
    change ((1+trialSeries r (normalizedTrialTerm P deg a r w) i)*
      trialProduct r (normalizedTrialTerm P deg a r w) L).coeff 0=1
    rw [Polynomial.coeff_mul_zero,coeff_add,hF,ih]
    simp

theorem normalize_trialProduct_formula (P Q : (ZMod p)[X]) (c : ZMod p)
    (hc : c≠0) (hQ : Q.coeff 0=1) (hP : P=Polynomial.C c*Q) :
    P.coeff 0=c ∧ Polynomial.C (P.coeff 0)⁻¹*P=Q := by
  have h₀ : P.coeff 0=c := by rw [hP,coeff_C_mul,hQ,mul_one]
  exact ⟨h₀,by rw [h₀,hP,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]⟩

/-- Uniform decoder normalization gives the very polynomial on
which the simultaneous trial probability was proved. -/
theorem numbered_scalar_polynomial_normalize (P : NumberedPresentation N G)
    (coord : RowType (p-1) G ≃ Fin d) (r t : ℕ) (ht : r+1=2^t)
    (hR : 0<r) (hS : 0<S) (hN : N<p) (hp : 2<p) (hG : Fintype.card G<p)
    (w : Fin r → Fin d → Fin S) :
    letI : DecidableLE (TrialBase (Option (Fin r)) (p-1) G) := Classical.decRel _
    let J := scalarPolynomial P.digraph trialAction (ZMod p) (trialWeight (sampledWeights coord w))
    J.coeff 0≠0 ∧ Polynomial.C (J.coeff 0)⁻¹*J=P.trialProductFor coord r hS w := by
  classical
  letI : DecidableLE (TrialBase (Option (Fin r)) (p-1) G) := Classical.decRel _
  letI : Fintype (NontrivialComponent P.digraph) := Fintype.ofFinite _
  have hFormula := scalar_sample_product_formula P.ranked N P.vertex_count_le P.simple hN hG coord r hS w
  have hUnit : ((Fintype.card (TrialBase (Option (Fin r)) (p-1) G):ZMod p)^IsolateCount P.digraph*
      ∏ c : NontrivialComponent P.digraph, repUnit (classOfComponent P.ranked N P.vertex_count_le P.simple c))≠0 :=
    mul_ne_zero (pow_ne_zero _ (trial_base_unit r t ht hp hG))
      (Finset.prod_ne_zero_iff.mpr (fun _ _ => representative_unit_ne_zero hG _))
  have hQ : (P.trialProductFor coord r hS w).coeff 0=1 :=
    normalized_trialProduct_constant _ repDegree repUnit r hR hS
      (fun i => (representative_degree_spec i).1) _ _
  obtain ⟨h₀,h1⟩ := normalize_trialProduct_formula _ _ _ hUnit hQ hFormula
  exact ⟨h₀.symm ▸ hUnit,h1⟩

end Saf.Scalar
