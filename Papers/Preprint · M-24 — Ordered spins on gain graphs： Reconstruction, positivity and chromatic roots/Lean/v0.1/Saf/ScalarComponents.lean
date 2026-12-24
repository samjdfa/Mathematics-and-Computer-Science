import Saf.ScalarArcCount

open scoped BigOperators

namespace Saf.Scalar

variable {A V E G : Type*} [PartialOrder A] [Fintype A] [DecidableLE A]
  [Group G] [Fintype E] [Fintype V]

/-- The pointwise base-image inclusion identifies exactly the
complement of the marker-using assignments. -/
noncomputable def baseOrMarker (v : Anchors A → ℕ) :
    (V → A) ⊕ MarkerAssignments V v ≃ (V → Marked v) := by
  classical
  let toMarked : (V → A) ⊕ MarkerAssignments V v → (V → Marked v) :=
    Sum.elim (fun f x => .inl (f x)) Subtype.val
  apply Equiv.ofBijective toMarked
  constructor
  · rintro (f | f) (g | g) h
    · exact congrArg Sum.inl (funext fun x => Sum.inl.inj (congrFun h x))
    · obtain ⟨x,m,hm⟩ := g.property
      have he := congrFun h x
      change Sum.inl (f x) = g.val x at he
      rw [hm] at he
      contradiction
    · obtain ⟨x,m,hm⟩ := f.property
      have he := congrFun h x
      change f.val x = Sum.inl (g x) at he
      rw [hm] at he
      contradiction
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro f
    by_cases hf : UsesMarker f
    · exact ⟨.inr ⟨f,hf⟩,rfl⟩
    · have hb (x : V) : ∃ a, f x = .inl a := by
        cases h : f x with
        | inl a => exact ⟨a,rfl⟩
        | inr m => exact (hf ⟨x,m,h⟩).elim
      exact ⟨.inl (fun x => Classical.choose (hb x)),
        funext (fun x => (Classical.choose_spec (hb x)).symm)⟩

variable (D : GainDigraph V E G) (A₀ : RightAction G A)
  {v : Anchors A → ℕ} (hv : ∀ a g, v (actedAnchors A₀ a g) = v a)

/-- Reduction modulo p at the maximal arc count retains only base
assignments, each with unit weight. -/
theorem maximum_fold_residue (p R₀ z : ℕ) [NeZero p]
    (hMarker : ∀ a, p ∣ v a) (hR : Fintype.card E < R₀) (w : Anchors A → ℕ) :
    letI : Fintype (V → Marked v) := Fintype.ofFinite _
    let e := Fintype.card E
    let code := fun a => 1+R₀*w a
    (∑ f : V → Marked v,
        if totalCode D A₀ hv code f = e+R₀*z then (2:ZMod p)^totalError D A₀ hv f else 0) =
      ∑ f : V → A,
        if recordedArcs D A₀ hv (fun x => .inl (f x)) = Finset.univ ∧
          (∑ a, codeWeight D A₀ hv w (fun x => .inl (f x)) a) = z
        then (1:ZMod p) else 0 := by
  classical
  letI : Fintype (V → Marked v) := Fintype.ofFinite _
  letI : Fintype (MarkerAssignments V v) := Fintype.ofFinite _
  let e := Fintype.card E
  let code := fun a => 1+R₀*w a
  let term (f : V → Marked v) := if totalCode D A₀ hv code f = e+R₀*z
    then (2:ZMod p)^totalError D A₀ hv f else 0
  change (∑ f, term f) = _
  rw [← Fintype.sum_equiv (baseOrMarker v) _ _ (fun _ => rfl),Fintype.sum_sum_type]
  change (∑ f : V → A, term (fun x => .inl (f x))) +
    (∑ f : MarkerAssignments V v, term f.val) = _
  rw [show (∑ f : MarkerAssignments V v, term f.val) = 0 from
    folded_marker_contribution_zero D A₀ hv code p (e+R₀*z) hMarker,add_zero]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  let b : V → Marked v := fun x => .inl (f x)
  have hCode : totalCode D A₀ hv code b = e+R₀*z ↔
      recordedArcs D A₀ hv b = Finset.univ ∧ (∑ a, codeWeight D A₀ hv w b a) = z := by
    constructor
    · intro hc
      have hm := totalCode_count_mod D A₀ hv w R₀ b hR
      change totalCode D A₀ hv code b % R₀ = _ at hm
      rw [hc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hR] at hm
      have hFull : recordedArcs D A₀ hv b = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rwa [Finset.card_univ]
      refine ⟨hFull,?_⟩
      have hs := totalCode_count D A₀ hv w R₀ b
      change totalCode D A₀ hv code b = _ at hs
      rw [hc,← hm] at hs
      apply Nat.eq_of_mul_eq_mul_left (show 0 < R₀ by omega)
      omega
    · rintro ⟨hall,hweight⟩
      change totalCode D A₀ hv (fun a => 1+R₀*w a) b = _
      rw [totalCode_count,hall,Finset.card_univ,hweight]
  change term b = _
  unfold term
  rw [hCode]
  split
  · rename_i h
    rw [base_error_zero D A₀ hv f h.1,pow_zero]
  · rfl

section Components

variable {R : Type*} [CommSemiring R]

abbrev ComponentVertex (D : GainDigraph V E G) (c : Components D Set.univ) :=
  {x : V // Quotient.mk (componentSetoid D Set.univ) x = c}

abbrev ComponentArc (D : GainDigraph V E G) (c : Components D Set.univ) :=
  {e : E // Quotient.mk (componentSetoid D Set.univ) (D.tail e) = c}

theorem same_component (e : E) :
    (Quotient.mk (componentSetoid D Set.univ) (D.tail e) : Components D Set.univ) =
      Quotient.mk (componentSetoid D Set.univ) (D.head e) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,Set.mem_univ _,rfl,rfl⟩)

def componentDigraph (c : Components D Set.univ) :
    GainDigraph (ComponentVertex D c) (ComponentArc D c) G :=
  ⟨fun e => ⟨D.tail e,e.property⟩,
    fun e => ⟨D.head e,(same_component D e).symm.trans e.property⟩,fun e => D.gain e⟩

def vertexRestrictions : (V → A) ≃ (∀ c : Components D Set.univ, ComponentVertex D c → A) where
  toFun f _ x := f x.val
  invFun f x := f (Quotient.mk _ x) ⟨x,rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext c x
    obtain ⟨x,hx⟩ := x
    obtain rfl := hx
    rfl

def arcComponents : (Σ c : Components D Set.univ, ComponentArc D c) ≃ E where
  toFun e := e.2.val
  invFun e := ⟨Quotient.mk _ (D.tail e),⟨e,rfl⟩⟩
  left_inv e := by
    obtain ⟨c,⟨e,he⟩⟩ := e
    obtain rfl := he
    rfl
  right_inv _ := rfl

/-- Sum over all base assignments of the product of arc kernels.
The exact factorization includes the |A| factor for isolated vertices. -/
theorem component_product (K : E → A → A → R) :
    letI : ∀ c : Components D Set.univ, Fintype (ComponentArc D c) := fun _ => Fintype.ofFinite _
    letI : ∀ c : Components D Set.univ, Fintype (ComponentVertex D c) := fun _ => Fintype.ofFinite _
    (∑ f : V → A, ∏ e : E, K e (f (D.tail e)) (f (D.head e))) =
      ∏ c : Components D Set.univ, ∑ g : ComponentVertex D c → A,
        ∏ e : ComponentArc D c, K e.val (g ((componentDigraph D c).tail e)) (g ((componentDigraph D c).head e)) := by
  classical
  letI : ∀ c : Components D Set.univ, Fintype (ComponentArc D c) := fun _ => Fintype.ofFinite _
  letI : ∀ c : Components D Set.univ, Fintype (ComponentVertex D c) := fun _ => Fintype.ofFinite _
  let L (c : Components D Set.univ) (g : ComponentVertex D c → A) :=
    ∏ e : ComponentArc D c, K e.val (g ((componentDigraph D c).tail e)) (g ((componentDigraph D c).head e))
  have he (f : V → A) :
      (∏ e : E, K e (f (D.tail e)) (f (D.head e))) =
        ∏ c, L c (vertexRestrictions (A := A) D f c) := by
    rw [← Fintype.prod_sigma]
    exact (Fintype.prod_equiv (arcComponents D) _ _ (fun e => rfl)).symm
  calc
    _ = ∑ g : ∀ c, ComponentVertex D c → A, ∏ c, L c (g c) :=
      Fintype.sum_equiv (vertexRestrictions (A := A) D) _ _ he
    _ = _ := by
      symm
      first
      | exact Fintype.prod_sum L
      | exact Finset.prod_univ_sum L

end Components
end Saf.Scalar
