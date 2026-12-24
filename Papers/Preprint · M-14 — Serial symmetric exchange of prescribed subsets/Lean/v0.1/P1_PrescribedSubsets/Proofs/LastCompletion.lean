import P1_PrescribedSubsets.Proofs.StreamingSpan
import P1_PrescribedSubsets.Proofs.ConcreteCliqueData

namespace BasisExchange.P1.BinaryTypes

open Set Submodule

variable {E : Type} {X : Set E} [Fintype E] [Fintype X]
  [DecidableEq X] [DecidableEq (Pair X)]

/-- The manuscript deletes completions that append d to a legal
ordering of S. It suffices to test each possible omitted
coordinate of the three-step prefix. -/
def lastCompletes (S : Finset (Pair X)) (d : Pair X) : Bool :=
  decide (S.card = 3 ∧ d ∉ S) &&
    legalTest Finset.univ (insert d S) &&
      (Finset.univ : Finset X).toList.any (fun j =>
        finiteChainTest 3 (Finset.univ.erase j) S)

theorem finiteChain_card {n : ℕ} {P : Finset X} {D : Finset (Pair X)}
    (h : FiniteChain n P D) : P.card = n ∧ D.card = n := by
  induction h with
  | start => simp
  | @step n P D x t h hx ht hl ih =>
    simp [Finset.card_insert_of_notMem hx,Finset.card_insert_of_notMem ht,ih]

theorem lastCompletes_iff (S : Finset (Pair X)) (d : Pair X) :
    lastCompletes S d = true ↔
      d ∉ S ∧ IsLegalFinite (Finset.univ : Finset X) (insert d S) ∧
        ∃ j : X, FiniteChain 3 (Finset.univ.erase j) S := by
  simp only [lastCompletes,Bool.and_eq_true,decide_eq_true_eq,legalTest_iff,List.any_eq_true,
    Finset.mem_toList,Finset.mem_univ,true_and,finiteChainTest_iff]
  constructor
  · rintro ⟨⟨⟨_,hd⟩,hleg⟩,j,hj⟩
    exact ⟨hd,hleg,j,hj⟩
  · rintro ⟨hd,hleg,j,hj⟩
    exact ⟨⟨⟨(finiteChain_card hj).2,hd⟩,hleg⟩,j,hj⟩

theorem lastCompletes_sound (S : Finset (Pair X)) (d : Pair X) (h : lastCompletes S d = true) :
    Chain X 4 X (↑(insert d S) : Set (Pair X)) := by
  obtain ⟨hd,hl,j,hj⟩ := (lastCompletes_iff S d).mp h
  have hh : FiniteChain 4 Finset.univ (insert d S) := by
    have he : insert j ((Finset.univ : Finset X).erase j) = Finset.univ :=
      Finset.insert_erase (Finset.mem_univ j)
    have hl' : IsLegalFinite (insert j (Finset.univ.erase j)) (insert d S) := by rwa [he]
    simpa only [he] using FiniteChain.step hj (Finset.notMem_erase _ _) hd hl'
  have hX : projectedSet (Finset.univ : Finset X) = X := by
    ext x
    exact ⟨fun ⟨z,_,rfl⟩ => z.property,fun hx => ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩⟩
  simpa only [hX] using finiteChain_sound hh

def manuscriptPool (U : Finset (Pair X)) (R : FiniteFamily X) (S : Finset (Pair X)) :
    Finset (Pair X) :=
  U.filter fun d => smallNonempty (insert d S) ⊆ R ∧ lastCompletes S d = false

theorem abstract_pool_subset_manuscript (U : Finset (Pair X)) (R : FiniteFamily X)
    (hU : (↑U : Set (Pair X)) = nonzero X) (S : Finset (Pair X)) :
    pool (asFamily R) (↑S : Set (Pair X)) ⊆ (↑(manuscriptPool U R S) : Set (Pair X)) := by
  intro d hd
  apply Finset.mem_filter.mpr
  refine ⟨by rw [← hU] at hd; exact hd.1,?_ ,?_⟩
  · apply (small_subsets_iff R (insert d S)).mpr
    simpa only [Finset.coe_insert] using hd.2.1
  · cases h : lastCompletes S d
    · rfl
    · exact (hd.2.2 (by simpa only [Finset.coe_insert] using lastCompletes_sound S d h)).elim

/-- Simultaneous manuscript deletions, with immediate propagation
to all retained supersets. -/
def manuscriptPrune {n : ℕ} (e : Fin n ≃ X × X) (U : Finset (Pair X))
    (R : FiniteFamily X) : FiniteFamily X :=
  R.filter fun S => ∀ D ∈ smallNonempty S, poolSpanTest e (manuscriptPool U R D) = true

theorem manuscriptPrune_run {n : ℕ} (e : Fin n ≃ X × X) (U : Finset (Pair X))
    (hU : (↑U : Set (Pair X)) = nonzero X) (R : FiniteFamily X) (hR : Run X (asFamily R)) :
    Run X (asFamily (manuscriptPrune e U R)) := by
  classical
  apply Run.prune hR
  · rintro _ ⟨S,hS,rfl⟩
    exact ⟨S,(Finset.mem_filter.mp hS).1,rfl⟩
  · rintro _ ⟨S,hS,rfl⟩ hh
    have he : ¬ ∀ D ∈ smallNonempty S, poolSpanTest e (manuscriptPool U R D) = true := by
      intro h
      exact hh ⟨S,Finset.mem_filter.mpr ⟨hS,h⟩,rfl⟩
    push_neg at he
    obtain ⟨D,hD,hfail⟩ := he
    obtain ⟨hsub,hne,_⟩ := Finset.mem_filter.mp hD
    refine ⟨↑D,Finset.coe_subset.mpr (Finset.mem_powerset.mp hsub),by simpa using hne,?_⟩
    intro h
    apply hfail
    exact (poolSpanTest_iff e _).mpr (span_mono
      (image_mono (abstract_pool_subset_manuscript U R hU D)) h)

theorem manuscriptRounds_run {n : ℕ} (e : Fin n ≃ X × X) (U : Finset (Pair X))
    (hU : (↑U : Set (Pair X)) = nonzero X) (k : ℕ) :
    Run X (asFamily (((manuscriptPrune e U)^[k]) (initialFinite U))) := by
  induction k with
  | zero =>
      rw [Function.iterate_zero_apply,initialFinite_asFamily U hU]
      exact Run.start
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact manuscriptPrune_run e U hU _ ih

/-- The reachability test does not depend on the proposed fourth type.
It is shared by all tests of a retained triple in one pool. -/
def reachesTriple (S : Finset (Pair X)) : Bool :=
  decide (S.card = 3) &&
    (Finset.univ : Finset X).toList.any (fun j => finiteChainTest 3 (Finset.univ.erase j) S)

theorem reachesTriple_iff (S : Finset (Pair X)) :
    reachesTriple S = true ↔ ∃ j : X, FiniteChain 3 (Finset.univ.erase j) S := by
  simp only [reachesTriple,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    Finset.mem_toList,Finset.mem_univ,true_and,finiteChainTest_iff]
  exact ⟨And.right,fun ⟨j,hj⟩ => ⟨(finiteChain_card hj).2,j,hj⟩⟩

theorem lastCompletes_factored (S : Finset (Pair X)) (d : Pair X) :
    lastCompletes S d = (reachesTriple S && (decide (d ∉ S) && legalTest Finset.univ (insert d S))) := by
  apply Bool.eq_iff_iff.mpr
  rw [lastCompletes_iff,Bool.and_eq_true,reachesTriple_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,legalTest_iff]
  exact ⟨fun ⟨hd,hl,h⟩ => ⟨h,hd,hl⟩,fun ⟨h,hd,hl⟩ => ⟨hd,hl,h⟩⟩

/-- If a triple is unreachable, every type survives its completion
test. Otherwise filter only by the final pair of square minors. -/
def removeCompletions {m : ℕ} (label : Fin m ↪ Pair X)
    (S : Finset (Pair X)) (D : Finset (Fin m)) : Finset (Fin m) :=
  if reachesTriple S then D.filter fun d =>
    (decide (label d ∉ S) && legalTest Finset.univ (insert (label d) S)) = false
  else D

theorem removeCompletions_eq {m : ℕ} (label : Fin m ↪ Pair X)
    (S : Finset (Pair X)) (D : Finset (Fin m)) :
    removeCompletions label S D = D.filter (fun d => lastCompletes S (label d) = false) := by
  ext d
  cases he : reachesTriple S <;>
    simp [removeCompletions,lastCompletes_factored,he]


end BasisExchange.P1.BinaryTypes
