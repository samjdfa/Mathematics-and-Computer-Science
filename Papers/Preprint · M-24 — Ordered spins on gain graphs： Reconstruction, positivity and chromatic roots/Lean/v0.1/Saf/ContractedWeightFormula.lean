import Saf.ActiveForestWeights

open Polynomial
open scoped BigOperators

namespace Saf

variable {G Q V E : Type*} [Group G] [Fintype G] [Fintype Q] [Nonempty Q] [PartialOrder Q]
  [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]
  {r : ℕ} {A : RightAction G Q} (I : StabilizerIndex A r)

noncomputable def contractedComponents (D : GainDigraph V E G) (B J : Finset E) (hBJ : B⊆J) :
    Components (contractEdges D B) (↑(J \ B)) ≃ Components D (↑J) := by
  classical
  let H := contractEdges D B
  let K := J \ B
  let q : V → Components D (↑B) := componentVertex D B
  let p : V → Components D (↑J) := componentVertex D J
  let h (x : V) : Components H (↑K) := Quotient.mk _ (q x)
  have hEq : B∪K=J := by
    ext e
    simp only [K,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · exact fun h => h.elim (fun h => hBJ h) And.left
    · intro he
      by_cases hb : e∈B
      · exact Or.inl hb
      · exact Or.inr ⟨he,hb⟩
  have hc (x y : V) : (componentSetoid H (↑K)).r (q x) (q y) ↔
      (componentSetoid D (↑J)).r x y := by
    simpa only [H,q,K,hEq] using contracted_component_equiv D B K x y
  let f₀ : Components D (↑B) → Components D (↑J) :=
    Quotient.lift p (fun _ _ h => Quotient.sound (component_mono D hBJ h))
  let f : Components H (↑K) → Components D (↑J) :=
    Quotient.lift f₀ (fun x y h => by
      revert h
      apply Quotient.inductionOn x
      intro u
      apply Quotient.inductionOn y
      intro w h
      exact Quotient.sound ((hc u w).mp h))
  let g : Components D (↑J) → Components H (↑K) :=
    Quotient.lift h (fun x y hxy => Quotient.sound ((hc x y).mpr hxy))
  refine ⟨f,g,?_,?_⟩
  · exact fun x => Quotient.inductionOn x (fun y => Quotient.inductionOn y (fun _ => rfl))
  · exact fun x => Quotient.inductionOn x (fun _ => rfl)

theorem contractedComponents_apply (D : GainDigraph V E G) (B J : Finset E) (hBJ : B⊆J)
    (x : V) : contractedComponents D B J hBJ (componentVertex (contractEdges D B) (J \ B)
      (componentVertex D B x))=componentVertex D J x := rfl

private theorem repeated_prefixIndicator {n : ℕ} (hn : 0<n) (b : ℕ) (i : Fin r) :
    (prefixIndicator b i)^n=prefixIndicator b i := by
  unfold prefixIndicator
  split <;> simp_all [Nat.ne_of_gt hn]

/-- The spin-counting and contraction proofs now give the
manuscript's exact kernel formula for the weight of the forest. -/
theorem contracted_forestWeight (D : GainDigraph V E G) (B J : Finset E)
    (hB : SpanningForest D B) (hJ : SpanningForest D J)
    (hCore : activityCore D J=B) (hAnti : ∀ x y : Q, x≤y → x=y) :
    forestWeight A D J=
      chainForestKernel I.probability (I.activePrefixBound D B hB)
        (contractEdges D B).tail (contractEdges D B).head (J \ B) := by
  classical
  let H := contractEdges D B
  let K := J \ B
  let P := I.activePrefixBound D B hB
  have hSub : B⊆J := hCore ▸ activityCore_subset D J
  let e := contractedComponents D B J hSub
  let q := componentVertex D B
  let d := componentVertex H K
  have he (v : V) : e (d (q v))=componentVertex D J v := contractedComponents_apply D B J hSub v
  rw [forestWeight_root_indices I D B J hB hJ hCore hAnti,
    forest_kernel_root_law H K (contracted_forest D B J hSub hJ) I.probability I.probability_pos P]
  let e' : (Components H (↑K) → Fin r) ≃ (Components D (↑J) → Fin r) :=
    Equiv.arrowCongr e (Equiv.refl (Fin r))
  symm
  refine Fintype.sum_equiv e' _ _ (fun j => ?_)
  have hej (v : V) : (e' j) (componentVertex D J v)=j (d (q v)) := by
    rw [← he]
    simp [e']
  have hProb : (∏ c : Components H (↑K), I.probability (j c))=
      ∏ c : Components D (↑J), I.probability ((e' j) c) :=
    Fintype.prod_equiv e _ _ (fun c => by simp [e'])
  rw [hProb]
  simp_rw [hej]
  congr 1
  have hFold := Fintype.prod_equiv (vertexComponentEquiv D B)
    (fun x => prefixIndicator (P (q x)) (j (d (q x))))
    (fun v => prefixIndicator (P v.1) (j (d v.1))) (fun _ => rfl)
  rw [hFold,Fintype.prod_sigma]
  refine Finset.prod_congr rfl (fun c _ => ?_)
  rw [Finset.prod_const,Finset.card_univ]
  exact (repeated_prefixIndicator (Fintype.card_pos : 0<Fintype.card (ComponentVertices D B c)) _ _).symm

variable [Nonempty V]

noncomputable def allowedForests (D : GainDigraph V E G) (allowed : Finset E → Prop) :
    Finset (Finset E) := by
  classical
  exact (Finset.univ : Finset E).powerset.filter (fun J => allowed J ∧ SpanningForest D J)

theorem normalized_forest_polynomial (D : GainDigraph V E G) (A : RightAction G Q)
    (allowed : Finset E → Prop)
    (hAllowed : ∀ J e, activeEdge D J e → allowed (toggleEdge J e) ↔ allowed J) :
    (normalizedNegative D allowed (successOn A D)).map (Rat.castHom ℝ)=
      ∑ J∈allowedForests D allowed,
        C (forestWeight A D J)*Polynomial.X^(Fintype.card V-1-J.card) := by
  classical
  ext i
  rw [coeff_map,normalized_coefficient D allowed (successOn A D) hAllowed,finset_sum_coeff]
  push_cast
  have hRank (J : Finset E) (hJ : SpanningForest D J) :
      Fintype.card V-1-J.card=i ↔ componentsCard D J=i+1 := by
    have hR := forest_card_rank D J hJ
    have hp : 0<componentsCard D J := Fintype.card_pos_iff.mpr ⟨Quotient.mk _ (Classical.choice ‹Nonempty V›)⟩
    omega
  rw [Finset.sum_div]
  symm
  calc
    _ = ∑ J∈(allowedForests D allowed).filter (fun J => componentsCard D J=i+1),
          ((forestAssignments D (successOn A D) J).card:ℝ)/(Fintype.card Q:ℝ)^(i+1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun J hJ => ?_)
      have hF := (Finset.mem_filter.mp hJ).2.2
      rw [coeff_C_mul_X_pow]
      by_cases he : componentsCard D J=i+1
      · simp [he,(hRank J hF).mpr he,forestWeight]
      · have hn := fun h => he ((hRank J hF).mp h)
        simp [he,hn,Ne.symm hn]
    _ = _ := by
      congr 1
      ext J
      simp [allowedForests,and_assoc]

noncomputable def shiftedForestPolynomial (D : GainDigraph V E G) (A : RightAction G Q)
    (allowed : Finset E → Prop) : ℝ[X] :=
  ((normalizedNegative D allowed (successOn A D)).map (Rat.castHom ℝ)).comp (Polynomial.X-1)

theorem shiftedForestPolynomial_eq (D : GainDigraph V E G) (A : RightAction G Q)
    (allowed : Finset E → Prop)
    (hAllowed : ∀ J e, activeEdge D J e → allowed (toggleEdge J e) ↔ allowed J) :
    shiftedForestPolynomial D A allowed=
      ∑ J∈allowedForests D allowed, C (forestWeight A D J)*(Polynomial.X-1)^(Fintype.card V-1-J.card) := by
  rw [shiftedForestPolynomial,normalized_forest_polynomial D A allowed hAllowed,finset_sum_comp]
  simp

end Saf
