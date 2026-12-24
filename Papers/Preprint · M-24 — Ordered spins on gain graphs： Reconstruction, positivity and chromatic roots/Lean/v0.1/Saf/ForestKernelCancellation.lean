import Saf.ContractedForests

open scoped BigOperators

namespace Saf

variable {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E] [Group G]
  {r : ℕ}

def vertexComponentEquiv (D : GainDigraph V E G) (J : Finset E) :
    V ≃ Σ c : Components D (↑J), ComponentVertices D J c :=
  ⟨fun v => ⟨componentVertex D J v,⟨v,rfl⟩⟩,fun p => p.2.val,fun _ => rfl,by
    rintro ⟨c,v,h⟩
    subst c
    rfl⟩

def edgeComponentEquiv (D : GainDigraph V E G) (J : Finset E) :
    J ≃ Σ c : Components D (↑J), ComponentEdges D J c :=
  ⟨fun e => ⟨componentVertex D J (D.tail e.val),⟨e,rfl⟩⟩,fun p => p.2.val,fun _ => rfl,by
    rintro ⟨c,e,h⟩
    subst c
    rfl⟩

theorem forest_kernel_component_probability (D : GainDigraph V E G) (J : Finset E)
    (hJ : SpanningForest D J) (p : Fin r → ℝ) (hp : ∀ i, 0<p i) (q : Components D (↑J) → Fin r) :
    (∏ v : V, p (q (componentVertex D J v)))*
      (∏ e∈J, chainDelta p (q (componentVertex D J (D.tail e)))
        (q (componentVertex D J (D.head e))))=
      ∏ c : Components D (↑J), p (q c) := by
  classical
  have hV := Fintype.prod_equiv (vertexComponentEquiv D J)
    (fun v => p (q (componentVertex D J v)))
    (fun v => p (q v.1)) (fun _ => rfl)
  have hEdge (e : E) (he : e∈J) :
      chainDelta p (q (componentVertex D J (D.tail e))) (q (componentVertex D J (D.head e)))=
        1/p (q (componentVertex D J (D.tail e))) := by
    rw [component_edge_same D J e he]
    simp [chainDelta]
  rw [hV,Finset.prod_congr rfl hEdge,← Finset.prod_attach]
  change (∏ v : Σ c, ComponentVertices D J c, p (q v.1))*
    (∏ e : J, 1/p (q (componentVertex D J (D.tail e.val))))=_
  rw [Fintype.prod_equiv (edgeComponentEquiv D J)
    (fun e : J => 1/p (q (componentVertex D J (D.tail e.val)))) (fun x => 1/p (q x.1)) (fun _ => rfl)]
  rw [Fintype.prod_sigma,Fintype.prod_sigma,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun c _ => ?_)
  simp only [Finset.prod_const,Finset.card_univ]
  rw [← forest_component_counts D J hJ c,pow_succ,div_pow,one_pow]
  have hP : p (q c) ^ Fintype.card (ComponentEdges D J c)≠0 := pow_ne_zero _ (hp _).ne'
  field_simp

noncomputable def prefixIndicator (b : ℕ) (i : Fin r) : ℝ :=
  if i.val<b then 1 else 0

theorem prefixWeight_factor (p : Fin r → ℝ) (b : ℕ) (i : Fin r) :
    prefixWeight p b i=p i*prefixIndicator b i := by
  unfold prefixWeight prefixIndicator
  split <;> simp

/-- The equal-index kernels reduce the independent vertex law
to one spin index per tree, with each local indicator retained. -/
theorem forest_kernel_root_law (D : GainDigraph V E G) (J : Finset E) (hJ : SpanningForest D J)
    (p : Fin r → ℝ) (hp : ∀ i, 0<p i) (b : V → ℕ) :
    chainForestKernel p b D.tail D.head J=
      ∑ q : Components D (↑J) → Fin r,
        (∏ c, p (q c))*(∏ x : V, prefixIndicator (b x) (q (componentVertex D J x))) := by
  classical
  let F := fun f : V → Fin r => (∏ x, prefixWeight p (b x) (f x))*
    ∏ e∈J, chainDelta p (f (D.tail e)) (f (D.head e))
  let S := (Finset.univ : Finset (V → Fin r)).filter (Ties D (↑J))
  have hZero (f : V → Fin r) (hf : ¬ Ties D (↑J) f) : F f=0 := by
    obtain ⟨e,he,hne⟩ : ∃ e∈J, f (D.tail e)≠f (D.head e) := by
      by_contra hn
      push_neg at hn
      exact hf hn
    have hEdge : chainDelta p (f (D.tail e)) (f (D.head e))=0 := by simp [chainDelta,hne]
    unfold F
    rw [Finset.prod_eq_zero he hEdge,mul_zero]
  have hSum : chainForestKernel p b D.tail D.head J=∑ f∈S,F f := by
    unfold chainForestKernel
    exact (Finset.sum_subset (Finset.filter_subset _ _) (fun f _ hf =>
      hZero f (fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))).symm
  let e₁ : S ≃ {f : V → Fin r // Ties D (↑J) f} :=
    ⟨fun f => ⟨f.val,(Finset.mem_filter.mp f.property).2⟩,
      fun f => ⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩⟩,
      fun _ => rfl,fun _ => rfl⟩
  let e := e₁.trans (copyChoiceEquiv D (↑J) r)
  have hE (q : Components D (↑J) → Fin r) : (e.symm q).val=q ∘ componentVertex D J := rfl
  have hTerm (q : Components D (↑J) → Fin r) :
      F (q ∘ componentVertex D J)=
        (∏ c, p (q c))*(∏ x : V, prefixIndicator (b x) (q (componentVertex D J x))) := by
    unfold F
    simp only [Function.comp_def,prefixWeight_factor,Finset.prod_mul_distrib]
    rw [mul_right_comm,forest_kernel_component_probability D J hJ p hp q]
  rw [hSum,← Finset.sum_attach]
  exact Fintype.sum_equiv e _ _ (fun f => by
    have hf := hTerm (e f)
    rwa [← hE,Equiv.symm_apply_apply] at hf)

end Saf
