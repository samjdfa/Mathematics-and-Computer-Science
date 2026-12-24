import P1_PrescribedSubsets.Proofs.IndexedPool

namespace BasisExchange.P1.BinaryTypes

open Set Submodule

variable {E : Type} {X : Set E} [Fintype E] [Fintype X]
  [DecidableEq X] [DecidableEq (Pair X)] {m n : ℕ}

def memoRows {α : Type} (f : Fin m → α) : Fin m → α :=
  let table := Array.ofFn f
  fun i => table[i.val]'(by simpa [table] using i.isLt)

@[simp] theorem memoRows_apply {α : Type} (f : Fin m → α) (i : Fin m) :
    memoRows f i = f i := by simp [memoRows]

def PoolTables.fromTest (test : Finset (Fin m) → Bool) : PoolTables m :=
  { singles := LabelMask.encode (Finset.univ.filter fun d => test {d} = true)
    pairRows := memoRows fun a =>
      LabelMask.encode (Finset.univ.filter fun d => test {d,a} = true)
    tripleRows := memoRows fun a => memoRows fun b =>
      LabelMask.encode (Finset.univ.filter fun d => test {d,a,b} = true) }

theorem PoolTables.fromTest_honest (label : Fin m ↪ Pair X) (R : FiniteFamily X)
    (test : Finset (Fin m) → Bool)
    (ht : ∀ S, S.Nonempty → S.card ≤ 3 → test S = true ↔ S.map label ∈ R) :
    (PoolTables.fromTest test).Honest label R := by
  refine ⟨?_,?_,?_⟩ <;> intros
  all_goals simp only [PoolTables.fromTest,memoRows_apply,LabelMask.has_encode,decide_eq_true_eq,
    Finset.mem_filter,Finset.mem_univ,true_and]
  · simpa using ht {_} (Finset.singleton_nonempty _) (by simp)
  · rw [ht _ (Finset.insert_nonempty _ _) (by
      have hh := Finset.card_insert_le (s := ({a} : Finset (Fin m))) d
      simp at hh
      omega)]
    simp
  · rw [ht _ (Finset.insert_nonempty _ _) (by
      have hh := Finset.card_insert_le (s := ({a,b} : Finset (Fin m))) d
      have hh' := Finset.card_insert_le (s := ({b} : Finset (Fin m))) a
      simp at hh'
      omega)]
    simp

/-- Read a nonempty set of at most three labels from the three tables. -/
def readSmall (T : PoolTables m) (S : Finset (Fin m)) : Bool :=
  match S.toList with
  | [a] => T.singles.has a
  | [a,b] => (T.pairRows a).has b
  | [a,b,c] => (T.tripleRows a b).has c
  | _ => false

theorem readSmall_correct (T : PoolTables m) (label : Fin m ↪ Pair X)
    (R : FiniteFamily X) (ht : T.Honest label R)
    (S : Finset (Fin m)) (hne : S.Nonempty) (hc : S.card ≤ 3) :
    readSmall T S = true ↔ S.map label ∈ R := by
  have hS : S.toList.toFinset = S := by simp
  have hl : S.toList.length = S.card := Finset.length_toList _
  cases hs : S.toList with
  | nil =>
    rw [hs] at hl
    exact (hne.ne_empty (Finset.card_eq_zero.mp hl.symm)).elim
  | cons a tail =>
    cases tail with
    | nil =>
      rw [hs] at hS
      rw [readSmall,hs,ht.1,← hS]
      simp
    | cons b tail =>
      cases tail with
      | nil =>
        rw [hs] at hS
        rw [readSmall,hs,ht.2.1,← hS]
        simp [Finset.pair_comm]
      | cons c tail =>
        cases tail with
        | nil =>
          rw [hs] at hS
          rw [readSmall,hs,ht.2.2,← hS]
          have h : insert (label c) {label a,label b} = {label a,label b,label c} := by
            ext x
            simp [or_assoc,or_left_comm,or_comm]
          simpa using congrArg (fun s => s ∈ R) h
        | cons d tail =>
          rw [hs] at hl
          simp only [List.length_cons] at hl
          omega

def labelSubsets (S : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  S.powerset.filter fun D => D.Nonempty ∧ D.card ≤ 3

private theorem subset_map_small {label : Fin m ↪ Pair X} {S : Finset (Fin m)}
    {D : Finset (Pair X)} (h : D ∈ smallNonempty (S.map label)) :
    ∃ D' ∈ labelSubsets S, D'.map label = D := by
  obtain ⟨hsub,hne,hc⟩ := Finset.mem_filter.mp h
  let D' := S.filter fun i => label i ∈ D
  have he : D'.map label = D := by
    ext d
    constructor
    · rintro hd
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
      exact (Finset.mem_filter.mp hi).2
    · rintro hd
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp hsub hd)
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hd⟩,rfl⟩
  refine ⟨D',Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_,?_⟩,he⟩
  · simpa [← he] using hne
  · simpa [← he] using hc

private theorem map_mem_small {label : Fin m ↪ Pair X} {S D : Finset (Fin m)}
    (h : D ∈ labelSubsets S) : D.map label ∈ smallNonempty (S.map label) := by
  obtain ⟨hsub,hne,hc⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hsub)),by simpa using hne,by simpa using hc⟩

def supportsOld (T : PoolTables m) (S : Finset (Fin m)) : Bool :=
  (labelSubsets S).toList.all (readSmall T)

theorem supportsOld_correct (T : PoolTables m) (label : Fin m ↪ Pair X)
    (R : FiniteFamily X) (ht : T.Honest label R) (S : Finset (Fin m)) :
    supportsOld T S = true ↔ smallNonempty (S.map label) ⊆ R := by
  rw [supportsOld,List.all_eq_true]
  constructor
  · intro h D hD
    obtain ⟨D',hD',rfl⟩ := subset_map_small hD
    have hh := Finset.mem_filter.mp hD'
    exact (readSmall_correct T label R ht D' hh.2.1 hh.2.2).mp
      (h D' (Finset.mem_toList.mpr hD'))
  · intro h D hD
    have hD' := Finset.mem_toList.mp hD
    have hh := Finset.mem_filter.mp hD'
    exact (readSmall_correct T label R ht D hh.2.1 hh.2.2).mpr (h (map_mem_small hD'))

private def asBits (e : Fin n ≃ X × X) : (X × X → F) ≃ₗ[F] BitRow n where
  toFun A i := A (e i)
  invFun A i := A (e.symm i)
  left_inv A := by funext i; simp
  right_inv A := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def targetBits (e : Fin n ≃ X × X) : BitRow n :=
  fun i => if (e i).1 = (e i).2 then 1 else 0

private theorem targetBits_eq (e : Fin n ≃ X × X) : targetBits e = asBits e (delta X) := by
  funext i
  by_cases h : (e i).1 = (e i).2 <;> simp [targetBits,asBits,delta,h]

def poolSpanStream (e : Fin n ≃ X × X) (C : Finset (Pair X)) : Bool :=
  streamSpan (targetBits e) (StreamBasis.zero n) (C.toList.map fun p => asBits e (outer p))

theorem poolSpanStream_iff (e : Fin n ≃ X × X) (C : Finset (Pair X)) :
    poolSpanStream e C = true ↔ poolSpanTest e C = true := by
  rw [poolSpanStream,streamSpan_zero_iff,targetBits_eq,poolSpanTest_iff]
  have hset : {a | a ∈ C.toList.map (fun p => asBits e (outer p))} =
      asBits e '' (outer '' (↑C : Set (Pair X))) := by
    ext a
    simp only [mem_setOf_eq,List.mem_map,Finset.mem_toList,Set.mem_image]
    exact ⟨fun ⟨p,hp,he⟩ => ⟨_,⟨p,hp,rfl⟩,he⟩,fun ⟨_,⟨p,hp,rfl⟩,he⟩ => ⟨p,hp,he⟩⟩
  rw [hset,← Submodule.map_span]
  exact ⟨fun ⟨b,hb,he⟩ => (asBits e).injective he ▸ hb,fun h => ⟨_,h,rfl⟩⟩

def indexedPoolRun (label : Fin m ↪ Pair X) (T : PoolTables m)
    (S : Finset (Fin m)) : Finset (Pair X) :=
  if supportsOld T S then
    (removeCompletions label (S.map label) (lookupPool T S).decode).map label
  else ∅

theorem indexedPoolRun_correct (label : Fin m ↪ Pair X) (T : PoolTables m)
    (R : FiniteFamily X) (ht : T.Honest label R) (S : Finset (Fin m)) :
    indexedPoolRun label T S = manuscriptPool (Finset.univ.map label) R (S.map label) := by
  rw [← indexedManuscriptPool_correct label T R ht S]
  have he : supportsOld T S = decide (smallNonempty (S.map label) ⊆ R) := by
    cases hs : supportsOld T S
    · have hn : ¬ smallNonempty (S.map label) ⊆ R := fun h =>
        Bool.false_ne_true (hs.symm.trans ((supportsOld_correct T label R ht S).mpr h))
      simp [hn]
    · exact (decide_eq_true_eq.mpr ((supportsOld_correct T label R ht S).mp hs)).symm
  simp [indexedPoolRun,indexedManuscriptPool,he,removeCompletions_eq]

def tableBatch (e : Fin n ≃ X × X) (label : Fin m ↪ Pair X) (T : PoolTables m) : PoolTables m :=
  PoolTables.fromTest (fun S => readSmall T S &&
    (labelSubsets S).toList.all (fun D => poolSpanStream e (indexedPoolRun label T D)))

theorem tableBatch_honest (e : Fin n ≃ X × X) (label : Fin m ↪ Pair X)
    (T : PoolTables m) (R : FiniteFamily X) (ht : T.Honest label R) :
    (tableBatch e label T).Honest label (manuscriptPrune e (Finset.univ.map label) R) := by
  apply PoolTables.fromTest_honest
  intro S hn hc
  simp only [Bool.and_eq_true,readSmall_correct T label R ht S hn hc, List.all_eq_true,
    Finset.mem_toList,poolSpanStream_iff,indexedPoolRun_correct label T R ht,manuscriptPrune,
    Finset.mem_filter]
  constructor
  · rintro ⟨hS,h⟩
    refine ⟨hS,fun D hD => ?_⟩
    obtain ⟨D',hD',rfl⟩ := subset_map_small hD
    exact h D' hD'
  · rintro ⟨hS,h⟩
    exact ⟨hS,fun D hD => h _ (map_mem_small hD)⟩

def initialTables (m : ℕ) : PoolTables m := PoolTables.fromTest (fun _ => true)

theorem initialTables_honest (label : Fin m ↪ Pair X) :
    (initialTables m).Honest label (initialFinite (Finset.univ.map label)) := by
  apply PoolTables.fromTest_honest
  intro S hn hc
  rw [mem_initialFinite]
  simp [hn,hc,Finset.map_subset_map]

def replayTables (e : Fin n ≃ X × X) (label : Fin m ↪ Pair X) : ℕ → PoolTables m
  | 0 => initialTables m
  | k+1 => tableBatch e label (replayTables e label k)

theorem replayTables_honest (e : Fin n ≃ X × X) (label : Fin m ↪ Pair X) (k : ℕ) :
    (replayTables e label k).Honest label
      (((manuscriptPrune e (Finset.univ.map label))^[k]) (initialFinite (Finset.univ.map label))) := by
  induction k with
  | zero => exact initialTables_honest label
  | succ k ih =>
    rw [replayTables,Function.iterate_succ_apply']
    exact tableBatch_honest e label _ _ ih

end BasisExchange.P1.BinaryTypes
