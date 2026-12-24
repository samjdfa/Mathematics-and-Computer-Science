import P1_PrescribedSubsets.Proofs.Threshold
import Mathlib.Data.List.Nodup

/-! Equivalence with Definition 1.1 in its literal ordering formulation.
A list of distinct labels gives the order of exchanges; every prefix
of the two lists must leave two bases. -/
namespace BasisExchange.P1.Serial
open Set Matroid
variable {E : Type}
set_option maxHeartbeats 1500000

def listSet (l : List E) : Set E := {a | a ∈ l}

@[simp] theorem listSet_nil : listSet ([] : List E) = ∅ := by ext a; simp [listSet]

@[simp] theorem listSet_snoc (l : List E) (a : E) :
    listSet (l ++ [a]) = insert a (listSet l) := by
  ext t; simp [listSet,or_comm]

/-- The order-of-labels form of a serial exchange. We also check the
empty prefix, which is exactly the original two bases. -/
def OrderedExchange (M : Matroid E) (A B X : Set E) : Prop :=
  ∃ xs ys : List E,
    xs.Nodup ∧ ys.Nodup ∧ xs.length = X.ncard ∧ ys.length = X.ncard ∧
    listSet xs = X ∧ listSet xs ⊆ A \ B ∧ listSet ys ⊆ B \ A ∧
    ∀ t ≤ X.ncard, Good M A B (listSet (xs.take t)) (listSet (ys.take t))

theorem path_orders {M : Matroid E} {A B P Q : Set E} {n : ℕ}
    (hA : M.IsBase A) (hB : M.IsBase B) (h : Path M A B n P Q) :
    ∃ xs ys : List E,
      xs.Nodup ∧ ys.Nodup ∧ xs.length = n ∧ ys.length = n ∧
      listSet xs = P ∧ listSet ys = Q ∧
      ∀ t ≤ n, Good M A B (listSet (xs.take t)) (listSet (ys.take t)) := by
  induction h with
  | start =>
    refine ⟨[],[],by simp,by simp,rfl,rfl,listSet_nil,listSet_nil,?_⟩
    intro t ht
    simpa [Good] using And.intro hA hB
  | @step n P Q a b hp ha hfa hb hfb hg ih =>
    obtain ⟨xs,ys,hxn,hyn,hxl,hyl,hx,hy,hgood⟩ := ih
    refine ⟨xs ++ [a],ys ++ [b],?_,?_,by simp [hxl],by simp [hyl],
      by simp [hx],by simp [hy],?_⟩
    · have hnot : a ∉ xs := by simpa [listSet] using (show a ∉ listSet xs by rwa [hx])
      simp [List.nodup_append,hxn,List.disjoint_left,hnot]
    · have hnot : b ∉ ys := by simpa [listSet] using (show b ∉ listSet ys by rwa [hy])
      simp [List.nodup_append,hyn,List.disjoint_left,hnot]
    · intro t ht
      by_cases ht' : t ≤ n
      · rw [List.take_append_of_le_length (by omega : t ≤ xs.length),
          List.take_append_of_le_length (by omega : t ≤ ys.length)]
        exact hgood t ht'
      · have ht'' : t = n+1 := by omega
        have htake1 : (xs ++ [a]).take t = xs ++ [a] :=
          List.take_of_length_le (by simp [hxl,ht''])
        have htake2 : (ys ++ [b]).take t = ys ++ [b] :=
          List.take_of_length_le (by simp [hyl,ht''])
        rw [htake1,htake2,listSet_snoc,listSet_snoc,hx,hy]
        exact hg

theorem next_not_mem_take {xs : List E} (hn : xs.Nodup) {t : ℕ} (ht : t < xs.length) :
    xs[t] ∉ listSet (xs.take t) := by
  intro h
  obtain ⟨j,hj,hje⟩ := List.mem_take_iff_getElem.mp h
  have he := hn.getElem_inj_iff.mp hje
  omega

theorem orders_path {M : Matroid E} {A B X : Set E}
    (h : OrderedExchange M A B X) : SerialExchange M A B X := by
  obtain ⟨xs,ys,hxn,hyn,hxl,hyl,hx,hxs,hys,hgood⟩ := h
  have hPath : ∀ t ≤ X.ncard, Path M A B t (listSet (xs.take t)) (listSet (ys.take t)) := by
    intro t
    induction t with
    | zero => intro _; simpa using (Path.start : Path M A B 0 ∅ ∅)
    | succ t ih =>
      intro ht
      have hxt : t < xs.length := by omega
      have hyt : t < ys.length := by omega
      let a := xs[t]
      let b := ys[t]
      have hga := hgood (t+1) ht
      rw [List.take_succ_eq_append_getElem hxt,List.take_succ_eq_append_getElem hyt,
        listSet_snoc,listSet_snoc] at hga ⊢
      exact Path.step (ih (by omega)) (hxs (List.getElem_mem hxt)) (next_not_mem_take hxn hxt)
        (hys (List.getElem_mem hyt)) (next_not_mem_take hyn hyt) hga
  have hp := hPath X.ncard (by omega)
  rw [← hxl,List.take_length, hxl, ← hyl,List.take_length,hyl,hx] at hp
  exact ⟨_,hp⟩

theorem serial_iff_ordered {M : Matroid E} {A B X : Set E}
    (hA : M.IsBase A) (hB : M.IsBase B) :
    SerialExchange M A B X ↔ OrderedExchange M A B X := by
  refine ⟨?_,orders_path⟩
  rintro ⟨Y,hY⟩
  obtain ⟨xs,ys,hxn,hyn,hxl,hyl,hx,hy,hp⟩ := path_orders hA hB hY
  have hs := path_subsets hY
  exact ⟨xs,ys,hxn,hyn,hxl,hyl,hx,hx ▸ hs.1,hy ▸ hs.2,hp⟩

/-- Theorem 1.2, positive half, in the explicit ordering formulation. -/
theorem threshold_positive {M : Matroid E} {A B X : Set E}
    (hfin : M.E.Finite) (hA : M.IsBase A) (hB : M.IsBase B)
    (hX : X ⊆ A \ B) (h3 : X.ncard ≤ 3) : OrderedExchange M A B X :=
  (serial_iff_ordered hA hB).mp (prescribed_at_most_three_finite hfin hA hB hX h3)

end BasisExchange.P1.Serial

namespace BasisExchange.P1.Obstruction
open Set Matroid Serial Represented

/-- Theorem 1.2, negative half, in the same explicit ordering formulation. -/
theorem threshold_negative (k : ℕ) (hk : 4 ≤ k) :
    let d := k-4
    ∃ (M : Matroid (ExtendedLabel d)) (v : ExtendedLabel d → ExtendedVec d)
      (A B X : Set (ExtendedLabel d)),
      M = vectorMatroid (K := F) v ∧ M.E.Finite ∧
      M.eRank = (↑(k+4) : ℕ∞) ∧ M.IsBase A ∧ M.IsBase B ∧ Disjoint A B ∧
      X ⊆ A \ B ∧ X.ncard = k ∧ ¬ OrderedExchange M A B X := by
  obtain ⟨M,v,A,B,X,hrep,hfin,hr,hA,hB,hd,hX,hkX,hn⟩ := prescribed_counterexample k hk
  exact ⟨M,v,A,B,X,hrep,hfin,hr,hA,hB,hd,hX,hkX,
    fun h => hn ((serial_iff_ordered hA hB).mpr h)⟩

end BasisExchange.P1.Obstruction
