import Saf.ActiveSpinMarks

open scoped BigOperators

namespace Saf

variable {G Q : Type*} [Group G] [Fintype G] [Fintype Q] [Nonempty Q] [PartialOrder Q]
  {r : ℕ} {A : RightAction G Q} (I : StabilizerIndex A r)

theorem index_product_law {C : Type*} [Fintype C] (f : (C → Fin r) → ℝ) :
    (∑ x : C → Q, f (I.index ∘ x))/(Fintype.card Q:ℝ)^(Fintype.card C)=
      ∑ j : C → Fin r, (∏ c, I.probability (j c))*f j := by
  classical
  let e : (C → Q) ≃ Σ j : C → Fin r, (∀ c, {x : Q // I.index x=j c}) where
    toFun x := ⟨I.index ∘ x,fun c => ⟨x c,rfl⟩⟩
    invFun j := fun c => (j.2 c).val
    left_inv _ := rfl
    right_inv := by
      rintro ⟨j,x⟩
      have h : (fun c => I.index (x c).val)=j := funext (fun c => (x c).property)
      refine Sigma.ext h ?_
      cases h
      exact heq_of_eq (funext (fun c => Subtype.ext rfl))
  have hTerm : (∑ x : C → Q, f (I.index ∘ x))=
      ∑ p : Σ j : C → Fin r, (∀ c, {x : Q // I.index x=j c}), f p.1 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hTerm,Fintype.sum_sigma,Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Finset.sum_const,Fintype.card_univ,nsmul_eq_mul,Fintype.card_pi,Nat.cast_prod]
  simp only [StabilizerIndex.probability,spinMass,Fintype.card_subtype,Finset.prod_div_distrib,
    Finset.prod_const,Finset.card_univ]
  ring

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]

noncomputable def activePrefixBound (D : GainDigraph V E G) (B : Finset E)
    (hB : SpanningForest D B) (c : Components D (↑B)) : ℕ :=
  I.markBound (componentTestGains D B hB c)

noncomputable def forestWeight (A : RightAction G Q) (D : GainDigraph V E G) (J : Finset E) : ℝ :=
  ((forestAssignments D (successOn A D) J).card:ℝ)/(Fintype.card Q:ℝ)^componentsCard D J

theorem membership_forestAssignments (D : GainDigraph V E G) (J : Finset E) (f : V → Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) :
    f∈forestAssignments D (successOn A D) J ↔
      EqualTransport A D J f ∧
      ∀ e∈externalActivity D J, A.act (f (D.tail e)) (D.gain e)≠f (D.head e) := by
  classical
  have hSuccess (e : E) : e∈successOn A D f ↔ A.act (f (D.tail e)) (D.gain e)=f (D.head e) := by
    simp only [successOn,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hAnti _ _,Eq.le⟩
  simp only [forestAssignments,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.subset_iff,EqualTransport,hSuccess]
  constructor
  · rintro ⟨h,hNo⟩
    exact ⟨h,fun e he hEq => hNo ⟨e,Finset.mem_filter.mpr ⟨(hSuccess e).mpr hEq,
      (externalActivity_mem D J e).mp he⟩⟩⟩
  · rintro ⟨h,hNo⟩
    refine ⟨h,?_⟩
    rintro ⟨e,he⟩
    obtain ⟨he,hAct⟩ := Finset.mem_filter.mp he
    exact hNo e ((externalActivity_mem D J e).mpr hAct) ((hSuccess e).mp he)

theorem transported_indices_tied (D : GainDigraph V E G) (J : Finset E) (f : V → Q)
    (hf : EqualTransport A D J f) : Ties D (↑J) (I.index ∘ f) := by
  intro e he
  change I.index (f (D.tail e))=I.index (f (D.head e))
  rw [← hf e he,I.transport]

theorem active_tests_as_prefixes (D : GainDigraph V E G) (B J : Finset E)
    (hB : SpanningForest D B) (hJ : SpanningForest D J)
    (hCore : activityCore D J=B) (f : V → Q) (hF : EqualTransport A D J f) :
    (∀ e∈externalActivity D J, A.act (f (D.tail e)) (D.gain e)≠f (D.head e)) ↔
      ∀ x, (I.index (f x)).val<I.activePrefixBound D B hB (componentVertex D B x) := by
  have hSub : B⊆J := hCore ▸ activityCore_subset D J
  have hAct : externalActivity D B=externalActivity D J :=
    hCore ▸ activityCore_same_activity D J hJ
  have hFB : EqualTransport A D B f := fun e he => hF e (hSub he)
  have hTie := transported_indices_tied I D B f hFB
  have hIndex {x y : V} (h : componentVertex D B x=componentVertex D B y) :
      I.index (f x)=I.index (f y) := hTie.component_constant (Quotient.exact h)
  constructor
  · intro h x
    apply (I.markBound_iff _ _).mpr
    intro g hg
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hActive,hComp⟩ := Finset.mem_filter.mp he
    rw [← hIndex hComp]
    exact fun hFix => h e (hAct ▸ hActive)
      ((core_active_test_iff I D B hB f hFB e ((externalActivity_mem D B e).mp hActive)).mpr hFix)
  · intro h e he hEq
    have he' : e∈externalActivity D B := hAct.symm ▸ he
    have hGain : activeTestGain D B hB e∈componentTestGains D B hB (componentVertex D B (D.tail e)) :=
      Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he',rfl⟩,rfl⟩
    exact (I.markBound_iff _ _).mp (h (D.tail e)) _ hGain
      ((core_active_test_iff I D B hB f hFB e ((externalActivity_mem D B e).mp he')).mp hEq)

theorem forestWeight_root_indices (D : GainDigraph V E G) (B J : Finset E)
    (hB : SpanningForest D B) (hJ : SpanningForest D J)
    (hCore : activityCore D J=B) (hAnti : ∀ x y : Q, x≤y → x=y) :
    forestWeight A D J=
      ∑ j : Components D (↑J) → Fin r, (∏ c, I.probability (j c))*
        (∏ x : V, prefixIndicator (I.activePrefixBound D B hB (componentVertex D B x))
          (j (componentVertex D J x))) := by
  classical
  let Z := forestAssignments D (successOn A D) J
  let p := (forest_potential D J hJ).choose
  let e := forestSpinEquiv A D J hJ
  let F (j : Components D (↑J) → Fin r) :=
    ∏ x : V, prefixIndicator (I.activePrefixBound D B hB (componentVertex D B x)) (j (componentVertex D J x))
  have hSpin (f : Components D (↑J) → Q) (x : V) :
      I.index ((e.symm f).val x)=I.index (f (componentVertex D J x)) :=
    I.transport _ _
  have hT (f : Components D (↑J) → Q) :
      (e.symm f).val∈Z ↔ ∀ x, (I.index (f (componentVertex D J x))).val<
        I.activePrefixBound D B hB (componentVertex D B x) := by
    rw [membership_forestAssignments D J _ hAnti,
      active_tests_as_prefixes I D B J hB hJ hCore _ (e.symm f).property]
    simp only [(e.symm f).property,true_and,hSpin]
  let valid (f : Components D (↑J) → Q) := ∀ x, (I.index (f (componentVertex D J x))).val<
    I.activePrefixBound D B hB (componentVertex D B x)
  let e' : Z ≃ {f : Components D (↑J) → Q // valid f} where
    toFun f := by
      let a : {a : V → Q // EqualTransport A D J a} :=
        ⟨f.val,((membership_forestAssignments D J _ hAnti).mp f.property).1⟩
      exact ⟨e a,(hT _).mp (by simpa [a] using f.property)⟩
    invFun f := ⟨(e.symm f.val).val,(hT _).mpr f.property⟩
    left_inv f := Subtype.ext (congrArg Subtype.val (e.symm_apply_apply _))
    right_inv f := Subtype.ext (e.apply_symm_apply _)
  have hCard := Fintype.card_congr e'
  rw [Fintype.card_coe,Fintype.card_subtype] at hCard
  have hInd (f : Components D (↑J) → Q) :
      F (I.index ∘ f)=(if valid f then 1 else 0) := by
    by_cases h : valid f
    · rw [if_pos h]
      exact Finset.prod_eq_one (fun x _ => if_pos (h x))
    · rw [if_neg h]
      obtain ⟨x,hx⟩ : ∃ x, ¬ ((I.index (f (componentVertex D J x))).val<
        I.activePrefixBound D B hB (componentVertex D B x)) := by
        by_contra hn
        push_neg at hn
        exact h hn
      exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)
  have hSum : (∑ f : Components D (↑J) → Q, F (I.index ∘ f))=(Z.card:ℝ) := by
    simp only [hInd,← Finset.sum_filter,Finset.sum_const, nsmul_eq_mul,mul_one]
    exact_mod_cast hCard.symm
  have hp := index_product_law I F
  rw [hSum] at hp
  exact hp

end Saf
