import P1_PrescribedSubsets.Proofs.CanonicalCertificate

/-! The saturated family computed by either deletion schedule. -/
namespace BasisExchange.P1.BinaryTypes

open Set Submodule

variable {E : Type} {X : Set E} [DecidableEq X] [DecidableEq (Pair X)] {n : ℕ}
  (e : Fin n ≃ X × X) (completes : Finset (Pair X) → Bool) (U : Finset (Pair X))

theorem finitePool_mono {R R' : FiniteFamily X} (h : R ⊆ R') (S : Finset (Pair X)) :
    finitePool completes U R S ⊆ finitePool completes U R' S := by
  intro d hd
  obtain ⟨hdU,hdR,hdc⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hdU,hdR.trans h,hdc⟩

theorem finitePrune_mono {R R' : FiniteFamily X} (h : R ⊆ R') :
    finitePrune e completes U R ⊆ finitePrune e completes U R' := by
  intro S hS
  refine Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hS).1,?_⟩
  rcases (Finset.mem_filter.mp hS).2 with he | hs
  · exact Or.inl he
  · apply Or.inr
    apply (poolSpanTest_iff e _).mpr
    apply span_mono (image_mono (Finset.coe_subset.mpr (finitePool_mono completes U h S)))
    exact (poolSpanTest_iff e _).mp hs

theorem span_empty_ne_identity (hne : Nonempty X) :
    delta X ∉ span F (∅ : Set (X × X → F)) := by
  obtain ⟨x⟩ := hne
  rw [Submodule.span_empty, Submodule.mem_bot]
  intro h
  have he := congrFun h (x,x)
  simpa [delta] using he

/-- The saturated rule already discards supersets of a failed test.
Optional propagation of deletions cannot change the fixed family. -/
theorem fixed_downward (hne : Nonempty X) {R : FiniteFamily X}
    (hfix : finitePrune e completes U R = R)
    {S T : Finset (Pair X)} (hS : S ∈ R) (hT : T ⊆ S) (ht : T.Nonempty) (ht₃ : T.card ≤ 3) :
    T ∈ R := by
  classical
  by_contra hab
  have hp : finitePool completes U R S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hkeep := (Finset.mem_filter.mp hd).2.1
    apply hab
    apply hkeep
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (hT.trans (Finset.subset_insert _ _)),ht,ht₃⟩
  have hs : S.Nonempty := ht.mono hT
  have hSp : S ∈ finitePrune e completes U R := by rwa [hfix]
  have hb := (Finset.mem_filter.mp hSp).2.resolve_left hs.ne_empty
  apply span_empty_ne_identity hne
  simpa [hp] using (poolSpanTest_iff e _).mp hb

def saturatedFamily : FiniteFamily X :=
  untilStable (finitePrune e completes U) (initialFinite U).card (initialFinite U)

theorem saturatedFamily_fixed :
    finitePrune e completes U (saturatedFamily e completes U) = saturatedFamily e completes U :=
  untilStable_isFixed _ (finitePrune_subset e completes U) _

theorem saturatedFamily_subset_initial :
    saturatedFamily e completes U ⊆ initialFinite U := by
  rw [saturatedFamily, untilStable_eq_iterate]
  generalize (initialFinite U).card = k
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (finitePrune_subset e completes U _).trans ih

theorem fixed_subset_saturated {R : FiniteFamily X} (hR : R ⊆ initialFinite U)
    (hfix : finitePrune e completes U R = R) : R ⊆ saturatedFamily e completes U := by
  rw [saturatedFamily, untilStable_eq_iterate]
  generalize (initialFinite U).card = k
  induction k with
  | zero => exact hR
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hfix]
    exact finitePrune_mono e completes U ih

/-- A permitted deletion step, including propagation through a failed
proper subset, keeps any downward-closed family fixed by the full
parallel rule. This allows certificates written in any deletion order. -/
theorem fixed_subset_after_deletions (hne : Nonempty X)
    {T R R' : FiniteFamily X} (hfix : finitePrune e completes U T = T) (hTR : T ⊆ R)
    (hdelete : ∀ S ∈ R, S ∉ R' → ∃ D ⊆ S, D.Nonempty ∧ D.card ≤ 3 ∧
      poolSpanTest e (finitePool completes U R D) = false) :
    T ⊆ R' := by
  intro S hS
  by_contra hs
  obtain ⟨D,hDS,hD,hD₃,hfail⟩ := hdelete S (hTR hS) hs
  have hDT := fixed_downward e completes U hne hfix hS hDS hD hD₃
  have hspan : poolSpanTest e (finitePool completes U T D) = true := by
    have hh : D ∈ finitePrune e completes U T := by rwa [hfix]
    exact (Finset.mem_filter.mp hh).2.resolve_left hD.ne_empty
  have hp := (poolSpanTest_iff e _).mpr (span_mono
    (image_mono (Finset.coe_subset.mpr (finitePool_mono completes U hTR D)))
    ((poolSpanTest_iff e _).mp hspan))
  rw [hfail] at hp
  contradiction

theorem saturatedFamily_eq_of_fixed_deletion_run (hne : Nonempty X)
    (runs : ℕ → FiniteFamily X) (hstart : runs 0 = initialFinite U)
    (hsub : ∀ k, runs (k+1) ⊆ runs k)
    (hdelete : ∀ k S, S ∈ runs k → S ∉ runs (k+1) →
      ∃ D ⊆ S, D.Nonempty ∧ D.card ≤ 3 ∧
        poolSpanTest e (finitePool completes U (runs k) D) = false)
    (k : ℕ) (hfixed : finitePrune e completes U (runs k) = runs k) :
    runs k = saturatedFamily e completes U := by
  have hR (i : ℕ) : runs i ⊆ initialFinite U := by
    induction i with
    | zero => rw [hstart]
    | succ i ih => exact (hsub i).trans ih
  have hs : saturatedFamily e completes U ⊆ runs k := by
    induction k with
    | zero => rw [hstart]; exact saturatedFamily_subset_initial e completes U
    | succ k ih =>
      exact fixed_subset_after_deletions e completes U hne (saturatedFamily_fixed e completes U)
        ih (hdelete k)
  exact Finset.Subset.antisymm (fixed_subset_saturated e completes U (hR k) hfixed) hs

end BasisExchange.P1.BinaryTypes
