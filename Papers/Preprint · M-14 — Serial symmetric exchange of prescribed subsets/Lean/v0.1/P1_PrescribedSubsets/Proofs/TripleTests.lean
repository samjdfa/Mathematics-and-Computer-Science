import P1_PrescribedSubsets.Proofs.TemplatePlanes

/-! The projection and completion tests used by the finite deletion rule. -/
namespace BasisExchange.P1.BinaryTypes.FiveTrades

open Set Submodule
open scoped Classical BigOperators

def dot4 (u : Coord4) : Coord4 →ₗ[F] F :=
  ∑ i, u i • LinearMap.proj i

theorem dot4_apply (u w : Coord4) : dot4 u w = ∑ i, u i * w i := by
  simp [dot4, LinearMap.sum_apply, smul_eq_mul]

theorem dot4_symm (u w : Coord4) : dot4 u w = dot4 w u := by
  simp only [dot4_apply, mul_comm]

theorem dot4_unit (u : Coord4) (j : Fin 4) : dot4 u (e j) = u j := by
  simp [dot4_apply, e, mul_ite]

def omit (j : Fin 4) : Coord4 →ₗ[F] ({i : Fin 4 // i ≠ j} → F) :=
  LinearMap.pi fun i => LinearMap.proj i.val

theorem omit_eq_zero_iff (j : Fin 4) (w : Coord4) :
    omit j w = 0 ↔ w = w j • e j := by
  constructor
  · intro h
    funext i
    by_cases hi : i = j
    · subst i
      simp [e,Pi.smul_apply]
    · have he := congrFun h ⟨i,hi⟩
      change w i = 0 at he
      simp [e,hi,he,Pi.smul_apply]
  · intro h
    funext i
    have he := congrFun h i.val
    simpa [omit,e,i.property,Pi.smul_apply] using he

private theorem eq_kernel_of_annihilates
    (u : Fin 3 → Coord4) (hu : LinearIndependent F u)
    (x : Coord4) (hx : x ≠ 0) (h : ∀ i, dot4 x (u i) = 0) :
    span F (range u) = LinearMap.ker (dot4 x) := by
  have hle : span F (range u) ≤ LinearMap.ker (dot4 x) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have hs : Function.Surjective (dot4 x) := by
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! hzero
      exact hx (funext hzero)
    intro a
    refine ⟨(a / x j) • e j, ?_⟩
    rw [map_smul, dot4_unit, smul_eq_mul, div_mul_cancel₀ _ hj]
  apply Submodule.eq_of_le_of_finrank_le hle
  have hd := (dot4 x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, Submodule.finrank_top, Module.finrank_self,
    Module.finrank_pi, Module.finrank_self, Fintype.card_fin, mul_one] at hd
  rw [finrank_span_eq_card hu, Fintype.card_fin]
  omega

/-- A linearly independent triple has a nonzero normal in the binary
four-space. Its span is the whole kernel of that normal. -/
theorem triple_normal (u : Fin 3 → Coord4) (hu : LinearIndependent F u) :
    ∃ x : Coord4, x ≠ 0 ∧ span F (range u) = LinearMap.ker (dot4 x) := by
  let L : Coord4 →ₗ[F] (Fin 3 → F) := LinearMap.pi fun i => dot4 (u i)
  have hd := L.finrank_range_add_finrank_ker
  have hr : Module.finrank F (LinearMap.range L) ≤ 3 := by
    have hh := Submodule.finrank_mono (show LinearMap.range L ≤ ⊤ from le_top)
    simpa using hh
  have hn : ∃ x : Coord4, L x = 0 ∧ x ≠ 0 := by
    by_contra! hz
    have hk : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.mpr hz
    have h4 : Module.finrank F Coord4 = 4 := by simp
    rw [hk, Submodule.finrank_bot, add_zero, h4] at hd
    omega
  obtain ⟨x,hx,hne⟩ := hn
  refine ⟨x,hne,eq_kernel_of_annihilates u hu x hne ?_⟩
  intro i
  have h := congrFun hx i
  change dot4 (u i) x = 0 at h
  rwa [dot4_symm]

/-- The omitted coordinate is legal for a triple exactly when the
normal is nonzero in that coordinate. -/
theorem independent_omit_iff (u : Fin 3 → Coord4) (hu : LinearIndependent F u)
    (x : Coord4) (hx : span F (range u) = LinearMap.ker (dot4 x)) (j : Fin 4) :
    LinearIndependent F (omit j ∘ u) ↔ x j ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h hj
    have he : e j ∈ span F (range u) := by
      rw [hx, LinearMap.mem_ker, dot4_unit, hj]
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun F).mp he
    have hz : (∑ i, c i • (omit j ∘ u) i) = 0 := by
      have heq := congrArg (omit j) hc
      simp only [map_sum, map_smul] at heq
      rw [heq]
      exact (omit_eq_zero_iff j (e j)).mpr (by simp [e])
    have hzero : c = 0 := funext (h c hz)
    rw [hzero] at hc
    have hunit := congrFun hc j
    simp [e] at hunit
  · intro hj c hc i
    let w := ∑ k, c k • u k
    have hw : w ∈ span F (range u) := by
      apply Submodule.sum_mem
      intro k _
      exact Submodule.smul_mem _ _ (subset_span (mem_range_self k))
    have ho : omit j w = 0 := by
      simpa only [w, map_sum, map_smul, Function.comp_apply] using hc
    have hs := (omit_eq_zero_iff j w).mp ho
    rw [hx, LinearMap.mem_ker] at hw
    have hscalar : w j = 0 := by
      nth_rw 1 [hs] at hw
      rw [map_smul, dot4_unit, smul_eq_mul] at hw
      exact (mul_eq_zero.mp hw).resolve_right hj
    have hw0 : w = 0 := by
      rw [hs, hscalar, zero_smul]
    exact (Fintype.linearIndependent_iff.mp hu) c hw0 i

/-- A fourth column completes the triple if and only if its normal
evaluation is nonzero. This is the single-list completion test. -/
theorem independent_append_iff (u : Fin 3 → Coord4) (hu : LinearIndependent F u)
    (x : Coord4) (hx : span F (range u) = LinearMap.ker (dot4 x)) (d : Coord4) :
    LinearIndependent F (Sum.elim u (fun _ : Unit => d)) ↔ dot4 x d ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h hd
    have hm : d ∈ span F (range u) := by
      rw [hx]
      exact hd
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun F).mp hm
    let a : Fin 3 ⊕ Unit → F := Sum.elim c (fun _ => -1)
    have hz : ∑ i, a i • Sum.elim u (fun _ : Unit => d) i = 0 := by
      rw [Fintype.sum_sum_type]
      simp [a,hc]
    exact (neg_ne_zero.mpr one_ne_zero) (h a hz (Sum.inr ()))
  · intro hd c hz
    rw [Fintype.sum_sum_type] at hz
    have hz' : (∑ i : Fin 3, c (.inl i) • u i) + c (.inr ()) • d = 0 := by simpa using hz
    have hu' (i : Fin 3) : dot4 x (u i) = 0 := by
      have hm : u i ∈ span F (range u) := subset_span (mem_range_self i)
      rw [hx] at hm
      exact hm
    have he := congrArg (dot4 x) hz'
    simp only [map_add, map_sum, map_smul, hu', smul_zero, Finset.sum_const_zero,
      zero_add, map_zero, smul_eq_mul] at he
    have hlast := (mul_eq_zero.mp he).resolve_right hd
    rw [hlast, zero_smul, add_zero] at hz'
    rintro (i | ⟨⟩)
    · exact (Fintype.linearIndependent_iff.mp hu) (fun i => c (.inl i)) hz' i
    · exact hlast

theorem binary_nonzero_iff_one (s : F) : s ≠ 0 ↔ s = 1 := by
  fin_cases s <;> decide

/-- The two normal tests together are the binary criterion stated in
the reachable-triple paragraph of Appendix A. -/
theorem binary_completes_iff (u v : Fin 3 → Coord4)
    (hu : LinearIndependent F u) (hv : LinearIndependent F v)
    (x y : Coord4) (hx : span F (range u) = LinearMap.ker (dot4 x))
    (hy : span F (range v) = LinearMap.ker (dot4 y)) (d : Type4) :
    (LinearIndependent F (Sum.elim u (fun _ : Unit => d.1)) ∧
      LinearIndependent F (Sum.elim v (fun _ : Unit => d.2))) ↔
      dot4 x d.1 = 1 ∧ dot4 y d.2 = 1 := by
  rw [independent_append_iff u hu x hx, independent_append_iff v hv y hy,
    binary_nonzero_iff_one, binary_nonzero_iff_one]

end BasisExchange.P1.BinaryTypes.FiveTrades
