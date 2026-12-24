import Saf.ConnectedTrials

open scoped BigOperators

namespace Saf.Scalar

variable {A V E U F G : Type*} [PartialOrder A] [Fintype A] [DecidableLE A]
  [Group G] [Fintype E] [Fintype V] [Fintype U] [Fintype F]
  (D : GainDigraph V E G) (C : GainDigraph U F G) (A₀ : RightAction G A)
  {v : Anchors A → ℕ} (hv : ∀ a g, v (actedAnchors A₀ a g) = v a)

def disjointDigraph : GainDigraph (V ⊕ U) (E ⊕ F) G where
  tail := Sum.elim (Sum.inl ∘ D.tail) (Sum.inr ∘ C.tail)
  head := Sum.elim (Sum.inl ∘ D.head) (Sum.inr ∘ C.head)
  gain := Sum.elim D.gain C.gain

/-- The full positive integer scalar multiplies on disjoint unions. -/
theorem scalar_disjoint_product :
    scalarInteger (disjointDigraph D C) A₀ hv = scalarInteger D A₀ hv * scalarInteger C A₀ hv := by
  classical
  letI : Fintype (V → Marked v) := Fintype.ofFinite _
  letI : Fintype (U → Marked v) := Fintype.ofFinite _
  letI : Fintype (V ⊕ U → Marked v) := Fintype.ofFinite _
  let f : (V ⊕ U → Marked v) ≃ (V → Marked v) × (U → Marked v) :=
    ⟨fun a => (a ∘ Sum.inl,a ∘ Sum.inr),fun b => Sum.elim b.1 b.2,
      fun a => funext (fun x => by cases x <;> rfl),fun _ => rfl⟩
  have hLengths (a : V ⊕ U → Marked v) :
      totalLength (disjointDigraph D C) A₀ hv a =
        totalLength D A₀ hv (a ∘ Sum.inl)+totalLength C A₀ hv (a ∘ Sum.inr) := by
    unfold totalLength
    rw [Fintype.sum_sum_type]
    rfl
  calc
    scalarInteger (disjointDigraph D C) A₀ hv =
        ∑ b : (V → Marked v) × (U → Marked v),
          2^totalLength D A₀ hv b.1 * 2^totalLength C A₀ hv b.2 := by
      unfold scalarInteger
      exact Fintype.sum_equiv f _ _ (fun a => by rw [hLengths,pow_add]; rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum,← Finset.sum_mul,scalarInteger]

def edgeless (U G : Type*) : GainDigraph U Empty G :=
  ⟨Empty.elim,Empty.elim,Empty.elim⟩

theorem edgeless_value :
    scalarInteger (edgeless U G) A₀ hv = (Nat.card (Marked v))^(Fintype.card U) := by
  classical
  letI : Fintype (Marked v) := Fintype.ofFinite _
  letI : Fintype (U → Marked v) := Fintype.ofFinite _
  have h (a : U → Marked v) : totalLength (edgeless U G) A₀ hv a = 0 := by
    simp [totalLength]
  unfold scalarInteger
  simp [h,Fintype.card_fun,Nat.card_eq_fintype_card]

theorem scalarInteger_positive [Nonempty A] : 0 < scalarInteger D A₀ hv := by
  classical
  letI : Fintype (V → Marked v) := Fintype.ofFinite _
  let a : V → Marked v := fun _ => .inl (Classical.choice inferInstance)
  unfold scalarInteger
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨a,Finset.mem_univ _,Nat.pow_pos (by decide)⟩

/-- After the recovered nonisolated part is fixed, the scalar
determines the number of isolates because the common factor is
positive and the target has more than one point. -/
theorem isolates_from_scalar {W : Type*} [Fintype W] [Nonempty A]
    (hX : 1 < Nat.card (Marked v))
    (h : scalarInteger (disjointDigraph D (edgeless U G)) A₀ hv =
      scalarInteger (disjointDigraph D (edgeless W G)) A₀ hv) :
    Fintype.card U = Fintype.card W := by
  rw [scalar_disjoint_product,scalar_disjoint_product,edgeless_value,edgeless_value] at h
  have hPos := scalarInteger_positive D A₀ hv
  have he := Nat.eq_of_mul_eq_mul_left hPos h
  exact (pow_right_strictMono₀ hX).injective he

end Saf.Scalar
