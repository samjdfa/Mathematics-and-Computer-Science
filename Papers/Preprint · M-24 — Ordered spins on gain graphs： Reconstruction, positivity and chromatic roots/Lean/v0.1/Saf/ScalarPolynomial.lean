import Saf.ScalarComponents

open scoped BigOperators

namespace Saf.Scalar

variable {A V E G : Type*} [PartialOrder A] [Fintype A] [DecidableLE A]
  [Group G] [Fintype E] [Fintype V]
  (D : GainDigraph V E G) (A₀ : RightAction G A)
  {v : Anchors A → ℕ} (hv : ∀ a g, v (actedAnchors A₀ a g) = v a)

noncomputable def scalarKernel {R : Type*} [CommSemiring R]
    (w : Anchors A → ℕ) (e : E) (x y : A) : Polynomial R := by
  classical
  exact if h : A₀.act x (D.gain e) < y then
    Polynomial.X^(w ⟨(A₀.act x (D.gain e),y),h⟩) else 0

noncomputable def scalarPolynomial (R : Type*) [CommSemiring R] (w : Anchors A → ℕ) :=
  ∑ f : V → A, ∏ e : E, scalarKernel D A₀ (R := R) w e (f (D.tail e)) (f (D.head e))

private theorem prod_powers {R T : Type*} [CommMonoid R] [DecidableEq T]
    (s : Finset T) (x : R) (w : T → ℕ) :
    (∏ e ∈ s, x^(w e)) = x^(∑ e ∈ s, w e) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert e s he ih => rw [Finset.prod_insert he,Finset.sum_insert he,ih,pow_add]

/-- The coefficient polynomial obtained from the maximal-arc fold
has the actual assignment expansion with strict gain-labelled arcs. -/
theorem scalarPolynomial_coeff (R : Type*) [CommSemiring R] (w : Anchors A → ℕ) (z : ℕ) :
    (scalarPolynomial D A₀ R w).coeff z =
      ∑ f : V → A,
        if recordedArcs D A₀ hv (fun x => .inl (f x)) = Finset.univ ∧
          (∑ e, codeWeight D A₀ hv w (fun x => .inl (f x)) e) = z
        then (1:R) else 0 := by
  classical
  unfold scalarPolynomial
  rw [Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  let P := recordedArcs D A₀ hv (fun x => .inl (f x))
  have hRec (e : E) : e ∈ P ↔ A₀.act (f (D.tail e)) (D.gain e) < f (D.head e) := by
    simp only [P,recordedArcs,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  by_cases h : P = Finset.univ
  · have hp :
        (∏ e : E, scalarKernel D A₀ (R := R) w e (f (D.tail e)) (f (D.head e))) =
          Polynomial.X^(∑ e, codeWeight D A₀ hv w (fun x => .inl (f x)) e) := by
        rw [← prod_powers]
        refine Finset.prod_congr rfl (fun e _ => ?_)
        have he := (hRec e).mp (h.symm ▸ Finset.mem_univ e)
        simp [scalarKernel,codeWeight,markedAct,upper,lower,he]
    rw [hp,Polynomial.coeff_X_pow]
    simp [P] at h
    simp [h]
  · have he : ∃ e, e ∉ P := by
      by_contra hn
      push_neg at hn
      exact h (Finset.eq_univ_of_forall hn)
    obtain ⟨e,he⟩ := he
    have hz : scalarKernel D A₀ (R := R) w e (f (D.tail e)) (f (D.head e)) = 0 := by
      simp [scalarKernel,fun hu => he ((hRec e).mpr hu)]
    rw [Finset.prod_eq_zero (Finset.mem_univ e) hz,Polynomial.coeff_zero]
    simp [show recordedArcs D A₀ hv (fun x => .inl (f x)) ≠ Finset.univ from h]

/-- The integer fold followed by reduction gives the coefficients
of a polynomial factoring over the original connected components. -/
theorem max_fold_polynomial (p R₀ z : ℕ) [NeZero p]
    (hMarker : ∀ a, p ∣ v a) (hR : Fintype.card E < R₀) (w : Anchors A → ℕ) :
    letI : Fintype (V → Marked v) := Fintype.ofFinite _
    (∑ f : V → Marked v,
      if totalCode D A₀ hv (fun a => 1+R₀*w a) f = Fintype.card E+R₀*z then
        (2:ZMod p)^totalError D A₀ hv f else 0) = (scalarPolynomial D A₀ (ZMod p) w).coeff z := by
  rw [maximum_fold_residue D A₀ hv p R₀ z hMarker hR w,scalarPolynomial_coeff D A₀ hv]

section TrialBlocks

variable {B : Type*} [Fintype B] {R : Type*} [CommSemiring R] [Nonempty V]

private noncomputable def blockAssignments (tag : A → B) :
    (Σ b : B, V → {a : A // tag a = b}) ≃ {f : V → A // ∃ b, ∀ x, tag (f x) = b} := by
  classical
  let x₀ : V := Classical.choice inferInstance
  refine
    { toFun := fun f => ⟨fun x => (f.2 x).val,f.1,fun x => (f.2 x).property⟩
      invFun := fun f => ⟨tag (f.val x₀),fun x => ⟨f.val x,?_⟩⟩
      left_inv := ?_
      right_inv := fun _ => Subtype.ext rfl }
  · obtain ⟨b,hb⟩ := f.property
    exact (hb x).trans (hb x₀).symm
  · rintro ⟨b,g⟩
    have he := (g x₀).property
    apply Sigma.ext he
    cases he
    exact heq_of_eq (funext (fun x => Subtype.ext rfl))

/-- An arc factor vanishing across two incomparable blocks forces
each connected assignment to live in one block. The extra block and
the trial blocks therefore contribute additively to a component. -/
theorem connected_trial_blocks (tag : A → B) (K : E → A → A → R)
    (hD : Connected D) (hZero : ∀ e x y, tag x ≠ tag y → K e x y = 0) :
    letI : ∀ b : B, Fintype {a : A // tag a = b} := fun _ => Fintype.ofFinite _
    (∑ f : V → A, ∏ e : E, K e (f (D.tail e)) (f (D.head e))) =
      ∑ b : B, ∑ g : V → {a : A // tag a = b},
        ∏ e : E, K e (g (D.tail e)).val (g (D.head e)).val := by
  classical
  letI : ∀ b : B, Fintype {a : A // tag a = b} := fun _ => Fintype.ofFinite _
  let good (f : V → A) := ∃ b, ∀ x, tag (f x) = b
  letI : Fintype {f : V → A // good f} := Fintype.ofFinite _
  let L (f : V → A) := ∏ e : E, K e (f (D.tail e)) (f (D.head e))
  have hz (f : V → A) (hf : ¬ good f) : L f = 0 := by
    by_contra hp
    have hTie : Ties D Set.univ (tag ∘ f) := by
      intro e _
      by_contra he
      exact hp (Finset.prod_eq_zero (Finset.mem_univ e) (hZero e _ _ he))
    let x₀ : V := Classical.choice inferInstance
    exact hf ⟨tag (f x₀),fun x => hTie.component_constant (hD x x₀)⟩
  calc
    (∑ f, L f) = ∑ f ∈ Finset.univ.filter good, L f := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun f _ => by by_cases hf : good f <;> simp [hf,hz f hf])
    _ = ∑ f : {f : V → A // good f}, L f.val := by
      rw [Finset.sum_subtype]
      intro f
      simp [good]
    _ = _ := by
      rw [← Fintype.sum_equiv (blockAssignments tag) _ _ (fun _ => rfl),Fintype.sum_sigma]

end TrialBlocks
end Saf.Scalar
