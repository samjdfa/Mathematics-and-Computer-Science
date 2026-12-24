import P1_PrescribedSubsets.Proofs.BinaryElimination
import P1_PrescribedSubsets.Proofs.PairTests

/-! Finite deletion batches and their interpretation as abstract runs. -/
namespace BasisExchange.P1.BinaryTypes

open Set Submodule
open scoped Classical

variable {E : Type} {X : Set E} [DecidableEq X] [DecidableEq (Pair X)]

abbrev FiniteFamily (X : Set E) := Finset (Finset (Pair X))

def asFamily (R : FiniteFamily X) : Family X :=
  {S | ∃ T ∈ R, (↑T : Set (Pair X)) = S}

private theorem coe_member_asFamily (R : FiniteFamily X) (S : Finset (Pair X)) :
    (↑S : Set (Pair X)) ∈ asFamily R ↔ S ∈ R := by
  constructor
  · rintro ⟨T,hT,he⟩
    exact Finset.coe_injective he ▸ hT
  · exact fun h => ⟨S,h,rfl⟩

def initialFinite (U : Finset (Pair X)) : FiniteFamily X :=
  U.powersetCard 1 ∪ U.powersetCard 2 ∪ U.powersetCard 3

theorem mem_initialFinite (U : Finset (Pair X)) (S : Finset (Pair X)) :
    S ∈ initialFinite U ↔ S ⊆ U ∧ S.Nonempty ∧ S.card ≤ 3 := by
  simp only [initialFinite,Finset.mem_union,Finset.mem_powersetCard,← Finset.card_pos]
  omega

theorem initialFinite_asFamily [Fintype E] (U : Finset (Pair X))
    (hU : (↑U : Set (Pair X)) = nonzero X) :
    asFamily (initialFinite U) = initialFamily X := by
  ext S
  constructor
  · rintro ⟨T,hT,rfl⟩
    have hp := (mem_initialFinite U T).mp hT
    have hs : (↑T : Set (Pair X)) ⊆ U := Finset.coe_subset.mpr hp.1
    rw [hU] at hs
    exact ⟨hs,by simpa using hp.2.1,by simpa using hp.2.2⟩
  · rintro ⟨hsub,hne,hc⟩
    have hfin : S.Finite := (U.finite_toSet).subset (hU.symm ▸ hsub)
    let T := hfin.toFinset
    have hT : (↑T : Set (Pair X)) = S := hfin.coe_toFinset
    refine ⟨T,(mem_initialFinite U T).mpr ⟨?_,?_⟩,hT⟩
    · apply Finset.coe_subset.mp
      simpa only [hT,hU] using hsub
    · constructor
      · rcases hne with ⟨x,hx⟩
        exact ⟨x, hT.symm ▸ hx⟩
      · simpa only [← hT, Set.ncard_coe_finset] using hc

def smallNonempty (D : Finset (Pair X)) : FiniteFamily X :=
  D.powerset.filter fun S => S.Nonempty ∧ S.card ≤ 3

theorem small_subsets_iff [Fintype E] (R : FiniteFamily X) (D : Finset (Pair X)) :
    smallNonempty D ⊆ R ↔ survives (asFamily R) (↑D : Set (Pair X)) := by
  constructor
  · intro h S hS hn hc
    let T := S.toFinset
    have he : (↑T : Set (Pair X)) = S := Set.coe_toFinset _
    apply (he ▸ (coe_member_asFamily R T).mpr (h ?_))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.coe_subset.mp (he.symm ▸ hS)), ?_, ?_⟩
    · obtain ⟨p,hp⟩ := hn
      exact ⟨p,he.symm ▸ hp⟩
    · simpa only [← he, Set.ncard_coe_finset] using hc
  · intro h S hS
    obtain ⟨hd,hn,hc⟩ := Finset.mem_filter.mp hS
    apply (coe_member_asFamily R S).mp
    exact h _ (Finset.coe_subset.mpr (Finset.mem_powerset.mp hd))
      (by simpa using hn) (by simpa using hc)

def finitePool (completes : Finset (Pair X) → Bool)
    (U : Finset (Pair X)) (R : FiniteFamily X) (S : Finset (Pair X)) :
    Finset (Pair X) :=
  U.filter fun d => smallNonempty (insert d S) ⊆ R ∧ completes (insert d S) = false

theorem finitePool_coe [Fintype E]
    (completes : Finset (Pair X) → Bool)
    (hcomplete : ∀ D, completes D = true ↔ Chain X 4 X (↑D : Set (Pair X)))
    (U : Finset (Pair X)) (hU : (↑U : Set (Pair X)) = nonzero X)
    (R : FiniteFamily X) (S : Finset (Pair X)) :
    (↑(finitePool completes U R S) : Set (Pair X)) = pool (asFamily R) ↑S := by
  ext d
  change d ∈ finitePool completes U R S ↔ _
  rw [finitePool, Finset.mem_filter, small_subsets_iff, Finset.coe_insert]
  change d ∈ (↑U : Set _) ∧ _ ↔ _
  rw [hU]
  unfold pool
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨hd,hs,hf⟩
    refine ⟨hd,hs,?_⟩
    intro hh
    have he := (hcomplete (insert d S)).mpr (by simpa using hh)
    rw [he] at hf
    contradiction
  · rintro ⟨hd,hs,hf⟩
    refine ⟨hd,hs,?_⟩
    cases he : completes (insert d S) with
    | false => rfl
    | true => exact (hf (by simpa using (hcomplete _).mp he)).elim

private def indexEntries {n : ℕ} (e : Fin n ≃ X × X) : (X × X → F) ≃ₗ[F] BitRow n where
  toFun f i := f (e i)
  invFun f j := f (e.symm j)
  left_inv f := by funext j; rw [e.apply_symm_apply]
  right_inv f := by funext i; rw [e.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def indexedIdentity {n : ℕ} (e : Fin n ≃ X × X) : BitRow n :=
  fun i => if (e i).1 = (e i).2 then 1 else 0

private theorem indexedIdentity_eq {n : ℕ} (e : Fin n ≃ X × X) :
    indexedIdentity e = indexEntries e (delta X) := by
  funext i
  by_cases h : (e i).1 = (e i).2 <;> simp [indexedIdentity,indexEntries,delta,h]

def poolSpanTest {n : ℕ} (e : Fin n ≃ X × X) (D : Finset (Pair X)) : Bool :=
  spanTest n (D.toList.map (fun p => indexEntries e (outer p))) (indexedIdentity e)

theorem poolSpanTest_iff {n : ℕ} (e : Fin n ≃ X × X) (D : Finset (Pair X)) :
    poolSpanTest e D = true ↔ delta X ∈ span F (outer '' (↑D : Set (Pair X))) := by
  rw [poolSpanTest, indexedIdentity_eq, spanTest_iff]
  let L := indexEntries e
  have hSet : {b | b ∈ D.toList.map (fun p => L (outer p))} =
      L '' (outer '' (↑D : Set (Pair X))) := by
    ext b
    constructor
    · intro hb
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      exact ⟨_,⟨p,by simpa using hp,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact List.mem_map.mpr ⟨p,by simpa using hp,rfl⟩
  change L (delta X) ∈ span F {b | b ∈ D.toList.map (fun p => L (outer p))} ↔ _
  rw [hSet, ← Submodule.map_span]
  constructor
  · rintro ⟨z,hz,he⟩
    exact L.injective he ▸ hz
  · exact fun hz => ⟨_,hz,rfl⟩

/-- Simultaneous deletion of all nonempty sets with a failed pool test. -/
def finitePrune {n : ℕ} (e : Fin n ≃ X × X) (completes : Finset (Pair X) → Bool)
    (U : Finset (Pair X)) (R : FiniteFamily X) : FiniteFamily X :=
  R.filter fun S => S = ∅ ∨ poolSpanTest e (finitePool completes U R S) = true

theorem finitePrune_run [Fintype E] {n : ℕ} (e : Fin n ≃ X × X)
    (completes : Finset (Pair X) → Bool)
    (hcomplete : ∀ D, completes D = true ↔ Chain X 4 X (↑D : Set (Pair X)))
    (U : Finset (Pair X)) (hU : (↑U : Set (Pair X)) = nonzero X)
    (R : FiniteFamily X) (hR : Run X (asFamily R)) :
    Run X (asFamily (finitePrune e completes U R)) := by
  apply Run.prune hR
  · rintro _ ⟨T,hT,rfl⟩
    exact ⟨T,(Finset.mem_filter.mp hT).1,rfl⟩
  · rintro _ ⟨T,hT,rfl⟩ hf
    have hfail := fun h =>
      hf ⟨T,Finset.mem_filter.mpr ⟨hT,h⟩,rfl⟩
    have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hfail (Or.inl h)
    refine ⟨↑T,Subset.rfl,by simpa using hne,?_⟩
    intro hh
    apply hfail ∘ Or.inr
    apply (poolSpanTest_iff e (finitePool completes U R T)).mpr
    rw [finitePool_coe completes hcomplete U hU]
    exact hh

theorem finiteRounds_run [Fintype E] {n : ℕ} (e : Fin n ≃ X × X)
    (completes : Finset (Pair X) → Bool)
    (hcomplete : ∀ D, completes D = true ↔ Chain X 4 X (↑D : Set (Pair X)))
    (U : Finset (Pair X)) (hU : (↑U : Set (Pair X)) = nonzero X) (k : ℕ) :
    Run X (asFamily ((finitePrune e completes U)^[k] (initialFinite U))) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, initialFinite_asFamily U hU]
    exact Run.start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact finitePrune_run e completes hcomplete U hU _ ih

end BasisExchange.P1.BinaryTypes

namespace BasisExchange.P1.BinaryTypes

open Set

variable {E : Type} {X : Set E}

theorem finitePrune_subset [DecidableEq X] [DecidableEq (Pair X)] {n : ℕ} (e : Fin n ≃ X × X)
    (completes : Finset (Pair X) → Bool) (U : Finset (Pair X)) (R : FiniteFamily X) :
    finitePrune e completes U R ⊆ R := Finset.filter_subset _ _

/-- Descending finite deletion stabilizes after at most the initial
number of retained sets, independently of the order of deletions
within each simultaneous batch. -/
theorem descending_iteration_fixed {A : Type} (step : Finset A → Finset A)
    (hstep : ∀ R, step R ⊆ R) (R : Finset A) (n : ℕ) (hn : R.card ≤ n) :
    step ((step^[n]) R) = (step^[n]) R := by
  induction n generalizing R with
  | zero =>
    have hcard : R.card = 0 := by omega
    rw [Finset.card_eq_zero.mp hcard,Function.iterate_zero_apply]
    exact Finset.subset_antisymm (hstep ∅) (Finset.empty_subset _)
  | succ n ih =>
    by_cases hEq : step R = R
    · have hfix : ∀ k, (step^[k]) R = R := by
        intro k
        induction k with
        | zero => rfl
        | succ k hk => rw [Function.iterate_succ_apply',hk,hEq]
      rw [hfix,hEq]
    · have hlt : (step R).card < R.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hstep R,hEq⟩)
      rw [Function.iterate_succ_apply]
      exact ih (step R) (by omega)

end BasisExchange.P1.BinaryTypes

namespace BasisExchange.P1.BinaryTypes

/-- Stop a descending calculation as soon as a batch makes no change.
The finite fuel has exactly the same meaning as in the plain iteration. -/
def untilStable {α : Type} [DecidableEq α] (step : Finset α → Finset α) :
    ℕ → Finset α → Finset α
  | 0, R => R
  | k+1, R =>
    let new := step R
    if new = R then R else untilStable step k new

theorem untilStable_eq_iterate {α : Type} [DecidableEq α]
    (step : Finset α → Finset α) (k : ℕ) (R : Finset α) :
    untilStable step k R = (step^[k]) R := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [untilStable,Function.iterate_succ_apply]
    by_cases he : step R = R
    · rw [if_pos he,he]
      have hf : ∀ m, (step^[m]) R = R := by
        intro m
        induction m with
        | zero => rfl
        | succ m hm => rw [Function.iterate_succ_apply',hm,he]
      exact (hf k).symm
    · rw [if_neg he,ih]

theorem untilStable_isFixed {α : Type} [DecidableEq α] (step : Finset α → Finset α)
    (hstep : ∀ R, step R ⊆ R) (R : Finset α) :
    step (untilStable step R.card R) = untilStable step R.card R := by
  rw [untilStable_eq_iterate]
  exact descending_iteration_fixed step hstep R _ le_rfl

end BasisExchange.P1.BinaryTypes
