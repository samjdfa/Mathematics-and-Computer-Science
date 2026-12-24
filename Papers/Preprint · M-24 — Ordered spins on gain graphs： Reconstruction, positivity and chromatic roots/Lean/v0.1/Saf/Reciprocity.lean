import Saf.LinearExtensionFibers

open scoped BigOperators
open Polynomial

namespace Saf.OrderPolynomial

variable {P : Type*} [Fintype P] [PartialOrder P] {n : ℕ}

private noncomputable def lowerCount (x : P) :=
  ((Finset.univ : Finset P).filter (· < x)).card

private theorem lowerCount_strict : StrictMono (lowerCount (P := P)) := by
  classical
  intro x y hxy
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun z hz => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hz).2).trans hxy⟩,?_⟩
  intro h
  have hx : x ∈ Finset.univ.filter (· < y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy⟩
  exact lt_irrefl x ((Finset.mem_filter.mp (h.symm ▸ hx)).2)

private theorem exists_natural_labelling (e : P ≃ Fin (n+1)) :
    ∃ lab : P ≃ Fin (n+1), StrictMono lab := by
  classical
  let a := fun x : P => (n+1)*lowerCount x+(e x).val
  have hlt (x y : P) (h : lowerCount x < lowerCount y) : a x < a y := by
    have hmul : (n+1)*(lowerCount x+1) ≤ (n+1)*lowerCount y :=
      Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ] at hmul
    have hi := (e x).isLt
    change (n+1)*lowerCount x+(e x).val < (n+1)*lowerCount y+(e y).val
    omega
  have hinj : Function.Injective a := by
    intro x y h
    rcases lt_trichotomy (lowerCount x) (lowerCount y) with h₁ | h₁ | h₁
    · exact ((hlt x y h₁).ne h).elim
    · apply e.injective
      apply Fin.ext
      change (n+1)*lowerCount x+(e x).val = (n+1)*lowerCount y+(e y).val at h
      rw [h₁] at h
      omega
    · exact ((hlt y x h₁).ne h.symm).elim
  let σ := codeEnumeration e a hinj
  have hσ := codeEnumeration_mono e a hinj
  refine ⟨σ.symm,?_⟩
  intro x y h
  by_contra H
  have he := hσ.monotone (le_of_not_gt H)
  change a (σ (σ.symm y)) ≤ a (σ (σ.symm x)) at he
  rw [σ.apply_symm_apply,σ.apply_symm_apply] at he
  exact (hlt x y (lowerCount_strict h)).not_ge he

private noncomputable def subsetOfOrderEmb (f : Fin (n+1) ↪o Fin m) :
    {S : Finset (Fin m) // S.card = n+1} :=
  ⟨Finset.univ.image f,by
    rw [Finset.card_image_of_injective _ f.injective,Finset.card_univ,Fintype.card_fin]⟩

private noncomputable def orderEmbOfSubset (S : {S : Finset (Fin m) // S.card = n+1}) :
    Fin (n+1) ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun i => (S.val.orderIsoOfFin S.property i).val)
    (fun i j hij => (S.val.orderIsoOfFin S.property).strictMono hij)

private theorem subset_inverse (S : {S : Finset (Fin m) // S.card = n+1}) :
    subsetOfOrderEmb (orderEmbOfSubset S) = S := by
  apply Subtype.ext
  ext i
  simp only [subsetOfOrderEmb,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact (S.val.orderIsoOfFin S.property j).property
  · intro hi
    let e := S.val.orderIsoOfFin S.property
    exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

private theorem orderEmb_inverse (f : Fin (n+1) ↪o Fin m) :
    orderEmbOfSubset (subsetOfOrderEmb f) = f := by
  let S := (subsetOfOrderEmb f).val
  let e : Fin (n+1) ≃ S := Equiv.ofBijective
    (fun i => ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ he => f.injective (congrArg Subtype.val he),fun j => by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp j.property
      exact ⟨i,Subtype.ext hi⟩⟩
  let e' := S.orderIsoOfFin (subsetOfOrderEmb f).property
  have he : e'.toEquiv = e := two_sorted_enumerations
    (fun x : S => x.val.val) e'.toEquiv e
    (fun i j h => e'.strictMono h) (fun i j h => f.strictMono h)
  ext i
  exact congrArg (fun g : Fin (n+1) ≃ S => (g i).val) he

theorem chain_count (S : Finset ℕ) (hS : S ⊆ Finset.range n) (q : ℕ) :
    Nat.card (ChainSteps n q S) = (q-S.card+n).choose (n+1) := by
  classical
  rw [Nat.card_congr (stepShift S hS),Nat.card_congr (chainToSubset n (q-S.card))]
  let e : (Fin (n+1) ↪o Fin (q-S.card+n)) ≃
      {S : Finset (Fin (q-S.card+n)) // S.card = n+1} :=
    ⟨subsetOfOrderEmb,orderEmbOfSubset,orderEmb_inverse,subset_inverse⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have he : (Finset.univ : Finset (Finset (Fin (q-S.card+n)))).filter
      (fun S => S.card = n+1) = (Finset.univ : Finset (Fin (q-S.card+n))).powersetCard (n+1) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [he,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

private theorem map_count_extensions (lab : P ≃ Fin (n+1)) (hlab : StrictMono lab)
    (strict : Bool) (q : ℕ) :
    mapCount (P := P) strict q =
      ∑ σ : Extensions P n, (q-(descentSteps lab strict σ.val).card+n).choose (n+1) := by
  classical
  unfold mapCount
  rw [Nat.card_congr (linearExtensionFiber lab hlab strict q)]
  letI (σ : Extensions P n) : Fintype (ChainSteps n q (descentSteps lab strict σ.val)) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun σ _ => by
    rw [← Nat.card_eq_fintype_card,chain_count _ (descentSteps_subset lab strict σ.val)])

private theorem continuation_above {f g : ℚ[X]} (cutoff : ℕ)
    (h : ∀ q : ℕ, cutoff ≤ q → f.eval (q:ℚ) = g.eval (q:ℚ)) : f = g := by
  classical
  by_contra hne
  have hz : f-g ≠ 0 := sub_ne_zero.mpr hne
  let roots := (f-g).roots.toFinset
  let F (i : Fin (roots.card+1)) : roots :=
    ⟨((cutoff+i.val:ℕ):ℚ),by
      rw [Multiset.mem_toFinset,mem_roots hz]
      simpa [eval_sub] using sub_eq_zero.mpr (h (cutoff+i.val) (by omega))⟩
  have hf : Function.Injective F := by
    intro i j hij
    have he := congrArg Subtype.val hij
    change ((cutoff+i.val:ℕ):ℚ) = ((cutoff+j.val:ℕ):ℚ) at he
    have he' : cutoff+i.val = cutoff+j.val := by exact_mod_cast he
    exact Fin.ext (Nat.add_left_cancel he')
  have := Fintype.card_le_of_injective F hf
  simpa using this

private noncomputable def extensionPolynomial (lab : P ≃ Fin (n+1)) (strict : Bool) : ℚ[X] :=
  ∑ σ : Extensions P n,
    (binomial (n+1)).comp (X+C ((n-(descentSteps lab strict σ.val).card:ℕ):ℚ))

private theorem polynomial_extensions (lab : P ≃ Fin (n+1)) (hlab : StrictMono lab)
    (strict : Bool) : polynomial (P := P) strict = extensionPolynomial lab strict := by
  apply continuation_above n
  intro q hq
  rw [eval_nat,map_count_extensions lab hlab]
  push_cast
  simp only [extensionPolynomial,eval_finset_sum,eval_comp,eval_add,eval_X,eval_C]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  let d := (descentSteps lab strict σ.val).card
  have hd : d ≤ n := (Finset.card_le_card (descentSteps_subset lab strict σ.val)).trans_eq
    (Finset.card_range n)
  have he : q-d+n = q+(n-d) := by omega
  rw [he,Nat.cast_add,binomial_eval_nat]

/-- Weak and strict order polynomials are reciprocal over ℚ, including
the empty poset and all rational evaluation points. -/
theorem reciprocity (x : ℚ) :
    (polynomial (P := P) false).eval (-x) =
      (-1 : ℚ)^Fintype.card P * (polynomial (P := P) true).eval x := by
  classical
  by_cases hempty : Fintype.card P = 0
  · have hP : IsEmpty P := Fintype.card_eq_zero_iff.mp hempty
    letI := hP
    have hc (strict : Bool) : polynomial (P := P) strict = 1 := by
      apply continuation_above 0
      intro q _
      have hO : Ordered strict (fun i : P => isEmptyElim i : P → Fin q) := by
        cases strict <;> intro i <;> exact isEmptyElim i
      letI : Unique (Maps P strict q) :=
        ⟨⟨_,hO⟩,fun f => Subtype.ext (funext fun i => isEmptyElim i)⟩
      simp [eval_nat,mapCount]
    simp [hc,hempty]
  · let n := Fintype.card P-1
    have hn : Fintype.card P = n+1 := by dsimp [n]; omega
    let e : P ≃ Fin (n+1) := (Fintype.equivFin P).trans (Fin.castOrderIso hn).toEquiv
    obtain ⟨lab,hlab⟩ := exists_natural_labelling e
    rw [polynomial_extensions lab hlab false,polynomial_extensions lab hlab true,hn]
    simp only [extensionPolynomial,eval_finset_sum,eval_comp,eval_add,eval_X,eval_C,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    let d := (descentSteps lab false σ.val).card
    let t := (descentSteps lab true σ.val).card
    have h : d+t = n := complementary_steps lab σ.val
    have h₁ : n-d = t := by omega
    have h₂ : n-t = d := by omega
    change (binomial (n+1)).eval (-x+((n-d:ℕ):ℚ)) =
      (-1 : ℚ)^(n+1) * (binomial (n+1)).eval (x+((n-t:ℕ):ℚ))
    rw [h₁,h₂,show -x+(t:ℚ) = -(x-t) by ring,binomial_reflection]
    congr 2
    push_cast
    have h' : (d:ℚ)+(t:ℚ) = n := by exact_mod_cast h
    linarith

theorem strict_reciprocity (x : ℚ) :
    (polynomial (P := P) true).eval (-x) =
      (-1 : ℚ)^Fintype.card P * (polynomial (P := P) false).eval x := by
  rw [show (polynomial (P := P) false).eval x =
    (-1 : ℚ)^Fintype.card P * (polynomial (P := P) true).eval (-x) by
      simpa only [neg_neg] using reciprocity (P := P) (-x)]
  rw [← mul_assoc,← pow_add,show Fintype.card P+Fintype.card P=2*Fintype.card P by omega,pow_mul]
  norm_num

end Saf.OrderPolynomial
