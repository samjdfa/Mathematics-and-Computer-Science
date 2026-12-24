import Saf.BrokenCircuits

open scoped BigOperators

namespace Saf

variable {V E G : Type*} [Group G] [LinearOrder E]

private noncomputable def toggleGreatest (D : GainDigraph V E G)
    (success J : Finset E) : Finset E := by
  classical
  exact if h : (activeEdges D success J).Nonempty
    then toggleEdge J ((activeEdges D success J).max' h) else J

private theorem toggleGreatest_active (D : GainDigraph V E G) (success J : Finset E)
    (h : (activeEdges D success J).Nonempty) :
    (activeEdges D success (toggleGreatest D success J)).Nonempty ∧
      toggleGreatest D success (toggleGreatest D success J) = J := by
  classical
  let e := (activeEdges D success J).max' h
  have he : e ∈ activeEdges D success J := Finset.max'_mem _ _
  have hmax : ∀ t ∈ activeEdges D success J, t ≤ e := fun t ht => Finset.le_max' _ _ ht
  have he' : toggleGreatest D success J = toggleEdge J e := by simp [toggleGreatest,h,e]
  obtain ⟨heNew,hmNew⟩ := max_active_toggle D success J e he hmax
  rw [he']
  have hn : (activeEdges D success (toggleEdge J e)).Nonempty := ⟨e,heNew⟩
  refine ⟨hn,?_⟩
  have hnew : (activeEdges D success (toggleEdge J e)).max' hn = e :=
    le_antisymm (hmNew _ (Finset.max'_mem _ _)) (Finset.le_max' _ _ heNew)
  rw [toggleGreatest,dif_pos hn,hnew,toggle_involution]

private theorem toggle_inside_success (D : GainDigraph V E G) (success J : Finset E)
    (hJ : J ⊆ success) {e : E} (he : e ∈ activeEdges D success J) :
    toggleEdge J e ⊆ success := by
  have he' : e ∈ success := (Finset.mem_filter.mp he).1
  intro t ht
  by_cases h : t = e
  · exact h.symm ▸ he'
  · exact hJ ((toggle_mem_other J h).mp ht)

/-- The contribution of all subsets with a successful active edge
cancels in pairs. The weight may depend on the component partition
and membership in the dijoin family. -/
theorem cancel_active_subsets (D : GainDigraph V E G) (success : Finset E)
    (allowed : Finset E → Prop) (w : Finset E → ℚ)
    (hallowed : ∀ J e, activeEdge D J e → allowed (toggleEdge J e) ↔ allowed J)
    (hw : ∀ J e, activeEdge D J e → w (toggleEdge J e) = w J) :
    (∑ J ∈ success.powerset.filter (fun J => allowed J ∧ (activeEdges D success J).Nonempty),
      (-1 : ℚ)^J.card*w J) = 0 := by
  classical
  let S := success.powerset.filter (fun J => allowed J ∧ (activeEdges D success J).Nonempty)
  let f := toggleGreatest D success
  let term (J : Finset E) := (-1 : ℚ)^J.card*w J
  have hs (J : Finset E) (hj : J ∈ S) : J ⊆ success ∧ allowed J ∧ (activeEdges D success J).Nonempty := by
    simpa only [S,Finset.mem_filter,Finset.mem_powerset] using hj
  have hmap (J : Finset E) (hj : J ∈ S) : f J ∈ S ∧ f (f J) = J ∧ term (f J) = -term J := by
    obtain ⟨hsub,ha,hn⟩ := hs J hj
    let e := (activeEdges D success J).max' hn
    have he := Finset.max'_mem (activeEdges D success J) hn
    have hea : activeEdge D J e := (Finset.mem_filter.mp he).2
    have hf : f J = toggleEdge J e := by simp [f,toggleGreatest,hn,e]
    obtain ⟨hnew,hinv⟩ := toggleGreatest_active D success J hn
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_,hnew⟩,hinv,?_⟩
    · rw [hf]
      exact toggle_inside_success D success J hsub he
    · rw [hf]
      exact (hallowed J e hea).mpr ha
    · dsimp [term]
      rw [hf,toggle_sign,hw J e hea,neg_mul]
  have hImage : S.image f = S := by
    ext J
    constructor
    · intro hJ
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hJ
      exact (hmap T hT).1
    · intro hJ
      obtain ⟨hmap,hinv,_⟩ := hmap J hJ
      exact Finset.mem_image.mpr ⟨f J,hmap,hinv⟩
  have hInj : Set.InjOn f (↑S : Set (Finset E)) := by
    intro J hJ T hT he
    exact (hmap J hJ).2.1.symm.trans ((congrArg f he).trans (hmap T hT).2.1)
  have heq : (∑ J ∈ S, term J) = -(∑ J ∈ S, term J) := by
    calc
      _ = ∑ J ∈ S.image f, term J := by rw [hImage]
      _ = ∑ J ∈ S, term (f J) := Finset.sum_image hInj
      _ = ∑ J ∈ S, -term J := Finset.sum_congr rfl (fun J hJ => (hmap J hJ).2.2)
      _ = _ := Finset.sum_neg_distrib
  change (∑ J ∈ S, term J) = 0
  linarith

/-- The cancellation leaves just the subsets without an active
successful edge. -/
theorem surviving_subsets (D : GainDigraph V E G) (success : Finset E)
    (allowed : Finset E → Prop) (w : Finset E → ℚ)
    (hallowed : ∀ J e, activeEdge D J e → allowed (toggleEdge J e) ↔ allowed J)
    (hw : ∀ J e, activeEdge D J e → w (toggleEdge J e) = w J) :
    (∑ J ∈ success.powerset.filter allowed, (-1 : ℚ)^J.card*w J) =
      ∑ J ∈ success.powerset.filter (fun J => allowed J ∧ ¬ (activeEdges D success J).Nonempty),
        (-1 : ℚ)^J.card*w J := by
  classical
  let T := success.powerset.filter allowed
  let good := T.filter (fun J => ¬ (activeEdges D success J).Nonempty)
  let bad := T.filter (fun J => (activeEdges D success J).Nonempty)
  have hdis : Disjoint bad good := Finset.disjoint_left.mpr
    (fun J hJ hJ' => (Finset.mem_filter.mp hJ').2 ((Finset.mem_filter.mp hJ).2))
  have he : bad ∪ good = T := by ext J; simp [T,bad,good]; tauto
  change (∑ J ∈ T, (-1 : ℚ)^J.card*w J) = _
  rw [← he,Finset.sum_union hdis]
  have hb : (∑ J ∈ bad, (-1 : ℚ)^J.card*w J) = 0 := by
    simpa only [bad,T,Finset.filter_filter, and_comm] using
      cancel_active_subsets D success allowed w hallowed hw
  rw [hb,zero_add]
  simp only [good,T,Finset.filter_filter,and_comm]

end Saf
