import P1_PrescribedSubsets.Proofs.LastCompletion

namespace BasisExchange.P1.BinaryTypes

open Set
open scoped Classical

structure LabelMask (m : ℕ) where
  bits : ℕ

namespace LabelMask

def has {m : ℕ} (M : LabelMask m) (i : Fin m) : Bool := M.bits.testBit i.val

def insertBit {m : ℕ} (M : LabelMask m) (i : Fin m) : LabelMask m :=
  ⟨M.bits ||| (1 <<< i.val)⟩

def inter {m : ℕ} (M N : LabelMask m) : LabelMask m := ⟨M.bits &&& N.bits⟩

theorem has_inter {m : ℕ} (M N : LabelMask m) (i : Fin m) :
    (M.inter N).has i = (M.has i && N.has i) := by
  simp [inter,has,Nat.testBit_and]

theorem has_insertBit {m : ℕ} (M : LabelMask m) (i j : Fin m) :
    (M.insertBit i).has j = (M.has j || decide (j = i)) := by
  simp [insertBit,has,Nat.testBit_or,Nat.testBit_shiftLeft,Fin.ext_iff]
  by_cases h : i.val ≤ j.val
  · have hh : j.val-i.val = 0 ↔ j.val = i.val := by omega
    simp [h,hh,Nat.testBit_one]
  · have hn : j.val ≠ i.val := by omega
    simp [h,hn]

def encode {m : ℕ} (S : Finset (Fin m)) : LabelMask m :=
  S.toList.foldl insertBit ⟨0⟩

private theorem has_fold {m : ℕ} (xs : List (Fin m)) (M : LabelMask m) (i : Fin m) :
    (xs.foldl insertBit M).has i = (M.has i || decide (i ∈ xs)) := by
  induction xs generalizing M with
  | nil => simp
  | cons j xs ih => simp [List.foldl_cons,ih,has_insertBit,Bool.or_assoc]

@[simp] theorem has_encode {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    (encode S).has i = decide (i ∈ S) := by
  rw [encode,has_fold]
  simp [has]

def decode {m : ℕ} (M : LabelMask m) : Finset (Fin m) :=
  Finset.univ.filter fun i => M.has i = true

@[simp] theorem mem_decode {m : ℕ} (M : LabelMask m) (i : Fin m) :
    i ∈ M.decode ↔ M.has i = true := by simp [decode]

@[simp] theorem decode_encode {m : ℕ} (S : Finset (Fin m)) : (encode S).decode = S := by
  ext i
  simp

@[simp] theorem decode_inter {m : ℕ} (M N : LabelMask m) :
    (M.inter N).decode = M.decode ∩ N.decode := by
  ext i
  simp [has_inter,Bool.and_eq_true]

end LabelMask

variable {E : Type} {X : Set E} [DecidableEq X] [DecidableEq (Pair X)]

/-- Incidence masks for singletons, pairs and triples. Repeated labels
mean the corresponding smaller unordered set. -/
structure PoolTables (m : ℕ) where
  singles : LabelMask m
  pairRows : Fin m → LabelMask m
  tripleRows : Fin m → Fin m → LabelMask m

def PoolTables.Honest {m : ℕ} (T : PoolTables m) (label : Fin m ↪ Pair X)
    (R : FiniteFamily X) : Prop :=
  (∀ d, T.singles.has d = true ↔ {label d} ∈ R) ∧
  (∀ a d, (T.pairRows a).has d = true ↔ insert (label d) {label a} ∈ R) ∧
  (∀ a b d, (T.tripleRows a b).has d = true ↔
    insert (label d) (insert (label a) {label b}) ∈ R)

private def intersectRows {m : ℕ} (M : LabelMask m) (rows : List (LabelMask m)) : LabelMask m :=
  rows.foldl LabelMask.inter M

private theorem mem_intersectRows {m : ℕ} (M : LabelMask m)
    (rows : List (LabelMask m)) (i : Fin m) :
    i ∈ (intersectRows M rows).decode ↔ i ∈ M.decode ∧ ∀ B ∈ rows, i ∈ B.decode := by
  induction rows generalizing M with
  | nil => simp [intersectRows]
  | cons B rest ih =>
    rw [show intersectRows M (B::rest) = intersectRows (M.inter B) rest from rfl,ih]
    simp only [LabelMask.decode_inter,Finset.mem_inter,List.mem_cons,forall_eq_or_imp,and_assoc]

def lookupPool {m : ℕ} (T : PoolTables m) (S : Finset (Fin m)) : LabelMask m :=
  intersectRows T.singles
    ((S.toList.map T.pairRows) ++ ((S.toList.product S.toList).map
      (fun z => T.tripleRows z.1 z.2)))

/-- Each test involving a new label is read from incidence rows. The
old subsets of S can be checked once before inspecting the pool. -/
theorem lookupPool_correct {m : ℕ} (T : PoolTables m) (label : Fin m ↪ Pair X) (R : FiniteFamily X)
    (hT : T.Honest label R) (S : Finset (Fin m)) (d : Fin m) :
    d ∈ (lookupPool T S).decode ↔
      ∀ D ⊆ S.map label, D.card ≤ 2 → insert (label d) D ∈ R := by
  simp only [lookupPool,mem_intersectRows,LabelMask.mem_decode,List.mem_append,forall_or_left,
    List.forall_mem_map,List.mem_product,Finset.mem_toList,hT.1,hT.2.1,hT.2.2]
  constructor
  · rintro ⟨h₀,h₁,h₂⟩ D hD hcard
    by_cases hDe : D = ∅
    · simpa [hDe] using h₀
    · obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hDe
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (hD ha)
      have hrest : (D.erase (label i)).card ≤ 1 := by
        have h := Finset.card_erase_of_mem ha
        omega
      by_cases h₁e : D.erase (label i) = ∅
      · have he := Finset.insert_erase ha
        rw [h₁e] at he
        rw [← he]
        exact h₁ i hi
      · obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr h₁e
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp (hD (Finset.mem_of_mem_erase hb))
        have he : D.erase (label i) = {label j} := by
          apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hb)
          simpa using hrest
        rw [← Finset.insert_erase ha,he]
        exact h₂ (i,j) ⟨hi,hj⟩
  · intro h
    refine ⟨by simpa using h ∅ (Finset.empty_subset _) (by simp),?_,?_⟩
    · intro i hi
      exact h {label i} (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨i,hi,rfl⟩)) (by simp)
    · rintro ⟨i,j⟩ ⟨hi,hj⟩
      exact h {label i,label j}
        (Finset.insert_subset (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨j,hj,rfl⟩)))
        (by have hh := Finset.card_insert_le (label i) ({label j} : Finset (Pair X)); simpa using hh)

variable [Fintype E] [Fintype X]

def indexedManuscriptPool {m : ℕ} (label : Fin m ↪ Pair X)
    (T : PoolTables m) (R : FiniteFamily X) (S : Finset (Fin m)) : Finset (Pair X) :=
  if smallNonempty (S.map label) ⊆ R then
    ((lookupPool T S).decode.filter fun d => lastCompletes (S.map label) (label d) = false).map label
  else ∅

theorem indexedManuscriptPool_correct {m : ℕ} (label : Fin m ↪ Pair X)
    (T : PoolTables m) (R : FiniteFamily X) (hT : T.Honest label R)
    (S : Finset (Fin m)) :
    indexedManuscriptPool label T R S =
      manuscriptPool (Finset.univ.map label) R (S.map label) := by
  ext p
  by_cases hp : p ∈ Finset.univ.map label
  · obtain ⟨d,_,rfl⟩ := Finset.mem_map.mp hp
    simp only [manuscriptPool,Finset.mem_filter,Finset.mem_map,Function.Embedding.injective,
      exists_eq_right,Finset.mem_univ,true_and,smallNonempty_insert_subset]
    by_cases h : smallNonempty (S.map label) ⊆ R <;>
      simp [indexedManuscriptPool,h,lookupPool_correct T label R hT]
  · have hnot : ∀ d, label d ≠ p := fun d he => hp (Finset.mem_map.mpr ⟨d,Finset.mem_univ _,he⟩)
    simp [indexedManuscriptPool,manuscriptPool,Finset.mem_map,hp,hnot]

end BasisExchange.P1.BinaryTypes
