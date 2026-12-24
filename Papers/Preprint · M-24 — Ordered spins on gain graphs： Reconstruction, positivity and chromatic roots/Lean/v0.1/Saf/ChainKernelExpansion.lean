import Saf.AllForestLinks

open scoped BigOperators

namespace Saf

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {r : ℕ}

noncomputable def chainDelta (p : Fin r → ℝ) (i j : Fin r) : ℝ :=
  if i=j then 1/p i else 0

abbrev NonconstantMode (r : ℕ) := {j : Fin r // 0<j.val}

noncomputable def nonconstantKernel (p : Fin r → ℝ) (i j : Fin r) : ℝ :=
  ∑ a : NonconstantMode r, normalizedChainFn p a.val i*normalizedChainFn p a.val j

theorem chainDelta_add_split (p : Fin r → ℝ) (hp : ∀ i, 0<p i) (hSum : (∑ i, p i)=1)
    (i j : Fin r) :
    chainDelta p i j=1+nonconstantKernel p i j := by
  classical
  unfold chainDelta nonconstantKernel
  rw [chain_delta_const_split p hp hSum]
  rw [Finset.sum_subtype]
  intro x
  simp

noncomputable def prefixWeight (p : Fin r → ℝ) (b : ℕ) (i : Fin r) : ℝ :=
  if i.val<b then p i else 0

noncomputable def chainEdgeTerm (p : Fin r → ℝ) (b : V → ℕ) (l t : E → V) (L : Finset E) : ℝ :=
  ∑ f : V → Fin r, (∏ x, prefixWeight p (b x) (f x))*
    ∏ e∈L, nonconstantKernel p (f (l e)) (f (t e))

noncomputable def chainForestKernel (p : Fin r → ℝ) (b : V → ℕ) (l t : E → V) (J : Finset E) : ℝ :=
  ∑ f : V → Fin r, (∏ x, prefixWeight p (b x) (f x))*
    ∏ e∈J, chainDelta p (f (l e)) (f (t e))

noncomputable def colorIncidences (l t : E → V) (L : Finset E) (c : L → NonconstantMode r) (x : V) :
    List (Fin r) :=
  (((Finset.univ : Finset L).filter (fun e => l e.val=x)).toList.map (fun e => (c e).val)) ++
  (((Finset.univ : Finset L).filter (fun e => t e.val=x)).toList.map (fun e => (c e).val))

private theorem colorIncidences_levels (l t : E → V) (L : Finset E) (c : L → NonconstantMode r)
    (x : V) : ∀ j∈colorIncidences l t L c x, 0<j.val := by
  intro j hj
  rcases List.mem_append.mp hj with h|h
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact (c e).property
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact (c e).property

noncomputable def colorVertexFactor (p : Fin r → ℝ) (b : V → ℕ) (l t : E → V)
    (L : Finset E) (c : L → NonconstantMode r) (x : V) (i : Fin r) : ℝ :=
  prefixWeight p (b x) i*((colorIncidences l t L c x).map (fun j => normalizedChainFn p j i)).prod

theorem colorVertexFactor_sum_nonneg (p : Fin r → ℝ) (hp : ∀ i, 0<p i)
    (hMass : ∀ j : Fin r, 0<j.val → levelPrefix p j.val≤p j)
    (b : V → ℕ) (l t : E → V) (L : Finset E) (c : L → NonconstantMode r) (x : V) :
    0≤∑ i, colorVertexFactor p b l t L c x i := by
  classical
  unfold colorVertexFactor prefixWeight
  simp only [ite_mul,zero_mul,← Finset.sum_filter]
  exact normalizedChain_mixed_prefix p hp hMass _ _ (colorIncidences_levels l t L c x)

private theorem incidence_product_swap (s : E → V) (L : Finset E) (f : V → Fin r)
    (g : L → Fin r → ℝ) :
    (∏ x : V, ∏ e∈(Finset.univ : Finset L).filter (fun e => s e.val=x), g e (f x)) =
      ∏ e : L, g e (f (s e.val)) := by
  classical
  simp only [Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  rw [Finset.prod_eq_single (s e.val)]
  · simp
  · intro x _ hx
    simp [hx,Ne.symm hx]
  · simp

theorem edge_coloring_product (p : Fin r → ℝ) (b : V → ℕ) (l t : E → V) (L : Finset E)
    (c : L → NonconstantMode r) (f : V → Fin r) :
    (∏ x, colorVertexFactor p b l t L c x (f x))=
      (∏ x, prefixWeight p (b x) (f x))*
      ∏ e : L, normalizedChainFn p (c e).val (f (l e.val))*
        normalizedChainFn p (c e).val (f (t e.val)) := by
  classical
  unfold colorVertexFactor colorIncidences
  simp only [List.map_append,List.prod_append,List.map_map,Function.comp_def,Finset.prod_toList,
    Finset.prod_mul_distrib]
  rw [incidence_product_swap l L f,incidence_product_swap t L f]

/-- The coefficient of using nonconstant modes on exactly L is
the sum over edge colorings of independent vertex moments. -/
theorem chainEdgeTerm_factorization (p : Fin r → ℝ) (b : V → ℕ) (l t : E → V) (L : Finset E) :
    chainEdgeTerm p b l t L=
      ∑ c : L → NonconstantMode r, ∏ x : V, ∑ i : Fin r, colorVertexFactor p b l t L c x i := by
  classical
  unfold chainEdgeTerm
  calc
    _ = ∑ f : V → Fin r, ∑ c : L → NonconstantMode r, ∏ x : V, colorVertexFactor p b l t L c x (f x) := by
      refine Finset.sum_congr rfl (fun f _ => ?_)
      rw [← Finset.prod_attach]
      change (∏ x, prefixWeight p (b x) (f x))*(∏ e : L, nonconstantKernel p (f (l e.val)) (f (t e.val)))=_
      simp only [nonconstantKernel]
      rw [Fintype.prod_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ => (edge_coloring_product p b l t L c f).symm)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c _ => (Fintype.prod_sum (colorVertexFactor p b l t L c)).symm)

theorem chainEdgeTerm_nonnegative (p : Fin r → ℝ) (hp : ∀ i, 0<p i)
    (hMass : ∀ j : Fin r, 0<j.val → levelPrefix p j.val≤p j)
    (b : V → ℕ) (l t : E → V) (L : Finset E) :
    0≤chainEdgeTerm p b l t L := by
  rw [chainEdgeTerm_factorization]
  exact Finset.sum_nonneg (fun c _ => Finset.prod_nonneg (fun x _ =>
    colorVertexFactor_sum_nonneg p hp hMass b l t L c x))

theorem chainForestKernel_expand (p : Fin r → ℝ) (hp : ∀ i, 0<p i) (hSum : (∑ i, p i)=1)
    (b : V → ℕ) (l t : E → V) (J : Finset E) :
    chainForestKernel p b l t J=∑ L∈J.powerset, chainEdgeTerm p b l t L := by
  classical
  unfold chainForestKernel
  simp_rw [chainDelta_add_split p hp hSum,
    DualityTests.powerset_product_expansion J,Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

end Saf
