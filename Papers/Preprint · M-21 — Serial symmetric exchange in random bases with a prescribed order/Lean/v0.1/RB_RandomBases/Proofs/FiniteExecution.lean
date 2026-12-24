import RB_RandomBases.Proofs.RevealPartition

namespace BasisExchange.RB

open scoped BigOperators Classical
noncomputable section

variable {Ω Obs H H' : Type}

structure ExecutionSplit (Ω Obs : Type) where
  parent : Finset Ω
  ordinary : Finset Ω
  spare : Finset Ω
  abort : Finset Ω
  observe : Ω → Obs
  nonempty : parent.Nonempty
  cover : ordinary ∪ spare ∪ abort = parent
  disjointOrdinarySpare : Disjoint ordinary spare
  disjointAbort : Disjoint (ordinary ∪ spare) abort

theorem ExecutionSplit.total (D : ExecutionSplit Ω Obs) :
    (D.ordinary.card : ℝ)/D.parent.card + (D.spare.card : ℝ)/D.parent.card +
      (D.abort.card : ℝ)/D.parent.card = 1 := by
  have hc := congrArg Finset.card D.cover
  rw [Finset.card_union_of_disjoint D.disjointAbort,
    Finset.card_union_of_disjoint D.disjointOrdinarySpare] at hc
  have hp : (0 : ℝ) < D.parent.card := by exact_mod_cast Finset.card_pos.mpr D.nonempty
  rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,hc,div_self hp.ne']

def ExecutionSplit.withSpare (D : ExecutionSplit Ω Obs)
    (ord : (D.ordinary.image D.observe : Finset Obs) → H)
    (sp : (D.spare.image D.observe : Finset Obs) → H')
    (b₁ b₂ : ℝ)
    (h₁ : (D.spare.card : ℝ)/D.parent.card+(D.abort.card : ℝ)/D.parent.card ≤ b₁)
    (h₂ : (D.abort.card : ℝ)/D.parent.card ≤ b₂) : WithSpare H H' b₁ b₂ where
  ordinary := revealBranches D.parent D.ordinary D.observe ord
  spare := revealBranches D.parent D.spare D.observe sp
  abort := (D.abort.card : ℝ)/D.parent.card
  abort_nonnegative := by positivity
  total := by rw [revealBranches_mass,revealBranches_mass]; exact D.total
  ordinary_miss := by rw [revealBranches_mass]; exact h₁
  full_miss := h₂

def ExecutionSplit.withoutSpare (D : ExecutionSplit Ω Obs)
    (ord : (D.ordinary.image D.observe : Finset Obs) → H)
    (h₀ : D.spare = ∅) (b : ℝ) (hb : (D.abort.card : ℝ)/D.parent.card ≤ b) :
    WithoutSpare H b where
  ordinary := revealBranches D.parent D.ordinary D.observe ord
  abort := (D.abort.card : ℝ)/D.parent.card
  abort_nonnegative := by positivity
  total := by rw [revealBranches_mass]; simpa [h₀] using D.total
  abort_le := hb

theorem ExecutionSplit.failure_partition (D : ExecutionSplit Ω Obs) (fail : Finset Ω)
    (h : D.abort ⊆ fail) :
    ((D.parent ∩ fail).card : ℝ)/D.parent.card =
      ((D.ordinary ∩ fail).card : ℝ)/D.parent.card +
        ((D.spare ∩ fail).card : ℝ)/D.parent.card+(D.abort.card : ℝ)/D.parent.card := by
  have h₁ : Disjoint (D.ordinary ∩ fail) (D.spare ∩ fail) :=
    D.disjointOrdinarySpare.mono Finset.inter_subset_left Finset.inter_subset_left
  have h₂ : Disjoint ((D.ordinary ∩ fail) ∪ (D.spare ∩ fail)) D.abort :=
    D.disjointAbort.mono_left (Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left)
  have he : D.parent ∩ fail = (D.ordinary ∩ fail) ∪ (D.spare ∩ fail) ∪ D.abort := by
    rw [← D.cover,Finset.union_inter_distrib_right,Finset.union_inter_distrib_right,
      Finset.inter_eq_left.mpr h]
  rw [he,Finset.card_union_of_disjoint h₂,Finset.card_union_of_disjoint h₁,
    Nat.cast_add,Nat.cast_add,add_div,add_div]

/-- Exact finite execution data for an ordinary-phase reveal process.
Continuation failures are counted on the same global matrix sample
space, and child fibers are obtained by the next observation. -/
structure CountedExecution (ρ : ℝ) (Ω Obs : Type) (History : ℕ → ℕ → Type) where
  fiber : ∀ s r, History s r → Finset Ω
  fails : Finset Ω
  finished : ∀ r (h : History 0 r), fiber 0 r h ∩ fails = ∅
  splitNoSpare : ∀ s (h : History (s+1) 0), ExecutionSplit Ω Obs
  splitSpare : ∀ s r (h : History (s+1) (r+1)), ExecutionSplit Ω Obs
  parentNoSpare : ∀ s h, (splitNoSpare s h).parent = fiber (s+1) 0 h
  parentSpare : ∀ s r h, (splitSpare s r h).parent = fiber (s+1) (r+1) h
  emptySpare : ∀ s h, (splitNoSpare s h).spare = ∅
  noSpareChild : ∀ s h, ((splitNoSpare s h).ordinary.image (splitNoSpare s h).observe : Finset Obs) →
    History s 0
  ordinaryChild : ∀ s r h, ((splitSpare s r h).ordinary.image (splitSpare s r h).observe : Finset Obs) →
    History s (r+1)
  spareChild : ∀ s r h, ((splitSpare s r h).spare.image (splitSpare s r h).observe : Finset Obs) →
    History (s+1) r
  noSpareFiber : ∀ s h o, fiber s 0 (noSpareChild s h o) =
    revealFiber (splitNoSpare s h).ordinary (splitNoSpare s h).observe o.val
  ordinaryFiber : ∀ s r h o, fiber s (r+1) (ordinaryChild s r h o) =
    revealFiber (splitSpare s r h).ordinary (splitSpare s r h).observe o.val
  spareFiber : ∀ s r h o, fiber (s+1) r (spareChild s r h o) =
    revealFiber (splitSpare s r h).spare (splitSpare s r h).observe o.val
  abortNoSpare : ∀ s h, (splitNoSpare s h).abort ⊆ fails
  abortWithSpare : ∀ s r h, (splitSpare s r h).abort ⊆ fails
  limitNoSpare : ∀ s h, ((splitNoSpare s h).abort.card : ℝ)/(splitNoSpare s h).parent.card ≤ ρ^(s+1)
  limitSpare : ∀ s r h, ((splitSpare s r h).spare.card : ℝ)/(splitSpare s r h).parent.card +
    ((splitSpare s r h).abort.card : ℝ)/(splitSpare s r h).parent.card ≤ ρ^(s+1)
  limitAbort : ∀ s r h, ((splitSpare s r h).abort.card : ℝ)/(splitSpare s r h).parent.card ≤ ρ^((s+1)+(r+1))

variable {ρ : ℝ} {History : ℕ → ℕ → Type} (T : CountedExecution ρ Ω Obs History)

def CountedExecution.process : HistoryProcess ρ History where
  noSpare s h := (T.splitNoSpare s h).withoutSpare (T.noSpareChild s h)
    (T.emptySpare s h) _ (T.limitNoSpare s h)
  withSpare s r h := (T.splitSpare s r h).withSpare (T.ordinaryChild s r h) (T.spareChild s r h)
    _ _ (T.limitSpare s r h) (T.limitAbort s r h)

theorem CountedExecution.failure_eq (s r : ℕ) (h : History s r) :
    T.process.failure s r h = ((T.fiber s r h ∩ T.fails).card : ℝ)/(T.fiber s r h).card := by
  induction hn : s+r using Nat.strong_induction_on generalizing s r with
  | h depth ih =>
    cases s with
    | zero => simp [HistoryProcess.failure,T.finished]
    | succ s =>
      cases r with
      | zero =>
        let S := T.splitNoSpare s h
        have he := revealBranches_failure S.parent S.ordinary T.fails S.observe (T.noSpareChild s h)
          (T.process.failure s 0) (fun o => by
            rw [ih _ (by omega) s 0 (T.noSpareChild s h o) rfl,T.noSpareFiber])
        have hp := S.failure_partition T.fails (T.abortNoSpare s h)
        change _ = _ at he
        rw [HistoryProcess.failure]
        change (revealBranches S.parent S.ordinary S.observe (T.noSpareChild s h)).expect
          (T.process.failure s 0) + (S.abort.card : ℝ)/S.parent.card = _
        rw [he,← T.parentNoSpare]
        simpa [S,T.emptySpare] using hp.symm
      | succ r =>
        let S := T.splitSpare s r h
        have ho := revealBranches_failure S.parent S.ordinary T.fails S.observe
          (T.ordinaryChild s r h) (T.process.failure s (r+1)) (fun o => by
            rw [ih _ (by omega) s (r+1) (T.ordinaryChild s r h o) rfl,T.ordinaryFiber])
        have hs := revealBranches_failure S.parent S.spare T.fails S.observe
          (T.spareChild s r h) (T.process.failure (s+1) r) (fun o => by
            rw [ih _ (by omega) (s+1) r (T.spareChild s r h o) rfl,T.spareFiber])
        rw [HistoryProcess.failure]
        change (revealBranches S.parent S.ordinary S.observe (T.ordinaryChild s r h)).expect
          (T.process.failure s (r+1)) +
          (revealBranches S.parent S.spare S.observe (T.spareChild s r h)).expect
          (T.process.failure (s+1) r) + (S.abort.card : ℝ)/S.parent.card = _
        rw [ho,hs,← T.parentSpare]
        exact (S.failure_partition T.fails (T.abortWithSpare s r h)).symm

theorem CountedExecution.bound (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 3/4) (s r : ℕ) (h : History s r) :
    ((T.fiber s r h ∩ T.fails).card : ℝ)/(T.fiber s r h).card ≤ 1000*(r+1)*ρ^(r+1) := by
  rw [← T.failure_eq]
  exact T.process.failure_bound hρ hρ' s r h

end
end BasisExchange.RB
