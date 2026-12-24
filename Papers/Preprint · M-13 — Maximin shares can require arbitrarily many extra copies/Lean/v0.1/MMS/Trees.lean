import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Competing trees (Lemma 1 and Appendix A)
A tree is specified by its root-to-leaf traces. At level k (depth k+1)
a vertex is the label x k. Equal labels at one level imply equal earlier
labels, so each vertex has a unique parent. The root is implicit.
There are no vertices outside these traces. Marks outside the tree
have no effect and may be deleted.
-/
namespace MMS.Trees
open Finset
open scoped Classical
noncomputable section
abbrev Trace := ℕ → ℕ
abbrev Forest := Finset Trace
abbrev Marks := ℕ → Finset ℕ
abbrev Quota := ℕ → ℕ

def Tree (h : ℕ) (T : Forest) : Prop :=
  T.Nonempty ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ k < h, x k = y k →
    ∀ j ≤ k, x j = y j

def Legal (h : ℕ) (q : Quota) (M : Marks) : Prop :=
  ∀ k < h, (M k).card ≤ q k

def Shared (h : ℕ) (q : Quota) (A B : Marks) : Prop :=
  ∀ k < h, (A k).card + (B k).card ≤ q k

def hits (h : ℕ) (M : Marks) (x : Trace) : ℕ :=
  ∑ j ∈ range h, if x j ∈ M j then 1 else 0

def Avoids (h : ℕ) (x : Trace) (M : Marks) : Prop :=
  ∀ j < h, x j ∉ M j

def Solo (d h : ℕ) (q : Quota) (T : Forest) : Prop :=
  ∃ M : Marks, Legal h q M ∧ ∀ x ∈ T, d ≤ hits h M x

def Conflict (h : ℕ) (q : Quota) (T U : Forest) : Prop :=
  ∀ A B : Marks, Shared h q A B →
    (∃ x ∈ T, Avoids h x A) ∨ (∃ x ∈ U, Avoids h x B)

-- The auxiliary tree has f phases. The last two fields ensure that
-- neither side disappears when the paths are split by majority color.
structure Aux (f : ℕ) where
  h : ℕ
  T : Forest
  q : Quota
  red : Marks
  blue : Marks
  tree : Tree h T
  height : f ≤ h
  pos : ∀ j < h, 0 < q j
  redOK : Legal h q red
  blueOK : Legal h q blue
  escape : ∀ M, Legal h q M → ∃ x ∈ T, Avoids h x M
  colors : ∀ x ∈ T, f ≤ hits h red x + hits h blue x
  allRed : ∃ x ∈ T, f ≤ hits h red x
  allBlue : ∃ x ∈ T, f ≤ hits h blue x

def root : Aux 0 where
  h := 0
  T := {fun _ => 0}
  q := fun _ => 1
  red := fun _ => ∅
  blue := fun _ => ∅
  tree := ⟨singleton_nonempty _, by simp⟩
  height := le_rfl
  pos := by simp
  redOK := by simp [Legal]
  blueOK := by simp [Legal]
  escape := by simp [Avoids]
  colors := by simp
  allRed := by simp
  allBlue := by simp

-- Enumerate the old leaves with labels 0,...,K-1.
def idx (T : Forest) (x : Trace) : ℕ :=
  if hx : x ∈ T then (Fintype.equivFin ↥T ⟨x,hx⟩).val else 0

theorem idx_lt {T : Forest} {x : Trace} (hx : x ∈ T) :
    idx T x < T.card := by
  rw [idx, dif_pos hx]
  simpa only [Fintype.card_coe] using (Fintype.equivFin ↥T ⟨x,hx⟩).isLt

theorem idx_inj {T : Forest} {x y : Trace} (hx : x ∈ T) (hy : y ∈ T)
    (he : idx T x = idx T y) : x = y := by
  rw [idx, dif_pos hx, idx, dif_pos hy] at he
  exact congrArg Subtype.val ((Fintype.equivFin ↥T).injective (Fin.ext he))

-- Auxiliary labels encode (old leaf, colored arm, continuation).
def node (i a b k : ℕ) := Nat.pair i (Nat.pair a (if k ≤ i then 0 else b))

def join (h : ℕ) {α : Type} (x y : ℕ → α) (k : ℕ) :=
  if k < h then x k else y (k-h)

theorem join_old {α : Type} {h k : ℕ} (x y : ℕ → α) (hk : k < h) :
    join h x y k = x k := if_pos hk

@[simp] theorem join_new {α : Type} (h j : ℕ) (x y : ℕ → α) :
    join h x y (h+j) = y j := by simp [join]

def grow (h : ℕ) (T : Forest) : Forest :=
  T.biUnion fun x =>
    (range (2^(idx T x+1))).biUnion fun a =>
      (range (2^T.card)).image fun b => join h x (node (idx T x) a b)

theorem mem_grow {h : ℕ} {T : Forest} {z : Trace} :
    z ∈ grow h T ↔ ∃ x ∈ T, ∃ a < 2^(idx T x+1), ∃ b < 2^T.card,
      join h x (node (idx T x) a b) = z := by
  simp [grow, mem_biUnion, mem_image]

theorem grow_tree {h : ℕ} {T : Forest} (ht : Tree h T) :
    Tree (h+T.card) (grow h T) := by
  constructor
  · obtain ⟨x,hx⟩ := ht.1
    exact ⟨_, mem_grow.mpr ⟨x,hx,0,by positivity,0,by positivity,rfl⟩⟩
  intro z hz w hw k hk he j hj
  obtain ⟨x,hx,a,_,b,_,rfl⟩ := mem_grow.mp hz
  obtain ⟨y,hy,c,_,e,_,rfl⟩ := mem_grow.mp hw
  by_cases hold : k < h
  · rw [join_old _ _ hold, join_old _ _ hold] at he
    rw [join_old _ _ (show j < h by omega), join_old _ _ (show j < h by omega)]
    exact ht.2 x hx y hy k hold he j hj
  simp only [join, if_neg hold, node, Nat.pair_eq_pair] at he
  have hxy := idx_inj hx hy he.1
  have hac := he.2.1
  subst y c
  by_cases hjold : j < h
  · simp [join, hjold]
  simp only [join, if_neg hjold, node]
  by_cases hs : j-h ≤ idx T x
  · simp [hs]
  · have hsk : ¬ k-h ≤ idx T x := by omega
    have hbe : b = e := by simpa [hsk] using he.2.2
    rw [hbe]

def tint (blue : Bool) (k : ℕ) : Finset ℕ :=
  (range (2^k)).image fun a => node k (if blue then 2^k+a else a) 0 k

theorem tint_bound (c : Bool) (j : ℕ) : (tint c j).card ≤ 2^j :=
  card_image_le.trans (by simp)

theorem tint_hit (c : Bool) (i b a : ℕ) (ha : a < 2^i) :
    node i (if c then 2^i+a else a) b i ∈ tint c i := by
  exact mem_image.mpr ⟨a, mem_range.mpr ha, by simp [node]⟩

theorem either_tint (i a b : ℕ) (ha : a < 2^(i+1)) :
    node i a b i ∈ tint false i ∨ node i a b i ∈ tint true i := by
  rw [pow_succ] at ha
  by_cases hs : a < 2^i
  · exact Or.inl (tint_hit false i b a hs)
  · right
    have ht := tint_hit true i b (a-2^i) (by omega)
    simpa [Nat.add_sub_of_le (show 2^i ≤ a by omega)] using ht

theorem hit_split (h K : ℕ) (M N : Marks) (x y : Trace) :
    hits (h+K) (join h M N) (join h x y) = hits h M x + hits K N y := by
  unfold hits
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [join_old _ _ (mem_range.mp hi), join_old _ _ (mem_range.mp hi)]
  · simp

theorem at_least_one {K : ℕ} {M : Marks} {x : Trace}
    {i : ℕ} (hi : i < K) (hm : x i ∈ M i) : 1 ≤ hits K M x := by
  have hl := single_le_sum
    (f := fun j => if x j ∈ M j then (1:ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  simpa only [if_pos hm, hits] using hl

-- Project every forbidden label at each of the first n levels
-- to an arm or continuation number. At most 2^n - 1 are forbidden.
theorem choose_fresh (M : Marks) (proj : ℕ → ℕ) (n : ℕ)
    (hm : ∀ j < n, (M j).card ≤ 2^j) :
    ∃ a < 2^n, ∀ j < n, ∀ v ∈ M j, proj v ≠ a := by
  let S := fun k => (range k).biUnion fun j => (M j).image proj
  have hb : ∀ k ≤ n, (S k).card < 2^k := by
    intro k
    induction k with
    | zero => simp [S]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : ((M k).image proj).card ≤ 2^k := card_image_le.trans (hm k hk)
      have hc : (S (k+1)).card ≤ (S k).card + ((M k).image proj).card := by
        simp only [S, range_add_one, biUnion_insert]
        exact (card_union_le _ _).trans (le_of_eq (Nat.add_comm _ _))
      rw [pow_succ]
      omega
  have hn : ¬ range (2^n) ⊆ S n := by
    intro h
    have hc := card_le_card h
    rw [card_range] at hc
    exact (Nat.not_le.mpr (hb n le_rfl)) hc
  obtain ⟨a,ha,hout⟩ := not_subset.mp hn
  refine ⟨a,mem_range.mp ha,?_⟩
  intro j hj v hv he
  exact hout (mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image.mpr ⟨v,hv,he⟩⟩)

theorem fresh_path (M : Marks) (K i : ℕ) (hi : i < K)
    (hm : ∀ j < K, (M j).card ≤ 2^j) :
    ∃ a < 2^(i+1), ∃ b < 2^K, Avoids K (node i a b) M := by
  obtain ⟨a,ha,havoid⟩ := choose_fresh M (fun n => (Nat.unpair (Nat.unpair n).2).1)
    (i+1) (fun j hj => hm j (by omega))
  obtain ⟨b,hb,havoid'⟩ := choose_fresh M (fun n => (Nat.unpair (Nat.unpair n).2).2) K hm
  refine ⟨a,ha,b,hb,?_⟩
  intro j hj hbad
  by_cases he : j ≤ i
  · exact havoid j (by omega) _ hbad (by simp [node])
  · exact havoid' j hj _ hbad (by simp [node, he])

theorem extend_color {f : ℕ} (A : Aux f) (M : Marks) (c : Bool)
    (h : ∃ x ∈ A.T, f ≤ hits A.h M x) :
    ∃ z ∈ grow A.h A.T, f+1 ≤ hits (A.h+A.T.card) (join A.h M (tint c)) z := by
  obtain ⟨x,hx,hh⟩ := h
  let i := idx A.T x
  let a := if c then 2^i+0 else 0
  have ha : a < 2^(i+1) := by
    have hp : 0 < 2^i := by positivity
    rw [pow_succ]
    unfold a
    split <;> omega
  refine ⟨_, mem_grow.mpr ⟨x,hx,a,ha,0,by positivity,rfl⟩,?_⟩
  rw [hit_split]
  exact Nat.add_le_add hh (at_least_one (idx_lt hx) (tint_hit c i 0 0 (by positivity)))

theorem extend_legal {h K : ℕ} {q : Quota} {M : Marks}
    (hm : Legal h q M) (c : Bool) :
    Legal (h+K) (join h q (fun j => 2^j)) (join h M (tint c)) := by
  intro k hk
  by_cases hold : k < h
  · simp only [join, if_pos hold]
    exact hm k hold
  simp only [join, if_neg hold]
  exact tint_bound c _

def step {f : ℕ} (A : Aux f) : Aux (f+1) where
  h := A.h + A.T.card
  T := grow A.h A.T
  q := join A.h A.q (fun j => 2^j)
  red := join A.h A.red (tint false)
  blue := join A.h A.blue (tint true)
  tree := grow_tree A.tree
  height := Nat.add_le_add A.height (card_pos.mpr A.tree.1)
  pos := by
    intro k hk
    unfold join
    split
    · exact A.pos k (by assumption)
    · positivity
  redOK := extend_legal A.redOK false
  blueOK := extend_legal A.blueOK true
  escape := by
    intro M hM
    have hprev : Legal A.h A.q M := by
      intro k hk
      simpa only [join_old _ _ hk] using hM k (by omega)
    obtain ⟨x,hx,hclear⟩ := A.escape M hprev
    have hnew : ∀ j < A.T.card, (M (A.h+j)).card ≤ 2^j := by
      intro j hj
      simpa only [join_new] using hM (A.h+j) (by omega)
    obtain ⟨a,ha,b,hb,hpath⟩ := fresh_path (fun j => M (A.h+j)) _ _ (idx_lt hx) hnew
    refine ⟨_, mem_grow.mpr ⟨x,hx,a,ha,b,hb,rfl⟩,?_⟩
    intro k hk
    by_cases he : k < A.h
    · rw [join_old _ _ he]
      exact hclear k he
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
      rw [join_new]
      exact hpath j (by omega)
  colors := by
    intro z hz
    obtain ⟨x,hx,a,ha,b,_,rfl⟩ := mem_grow.mp hz
    rw [hit_split, hit_split]
    have hprev := A.colors x hx
    rcases either_tint _ _ b ha with hr | hb
    · have hh := at_least_one (idx_lt hx) hr
      omega
    · have hh := at_least_one (idx_lt hx) hb
      omega
  allRed := extend_color A A.red false A.allRed
  allBlue := extend_color A A.blue true A.allBlue

def build : (f : ℕ) → Aux f
  | 0 => root
  | f+1 => step (build f)

def prune (h d : ℕ) (T : Forest) (M : Marks) :=
  T.filter fun x => d ≤ hits h M x

theorem prune_tree {f d : ℕ} (A : Aux f) (hd : d ≤ f)
    (M : Marks) (h : ∃ x ∈ A.T, f ≤ hits A.h M x) :
    Tree A.h (prune A.h d A.T M) := by
  obtain ⟨x,hx,hh⟩ := h
  exact ⟨⟨x, mem_filter.mpr ⟨hx,hd.trans hh⟩⟩, fun u hu v hv =>
    A.tree.2 u (mem_filter.mp hu).1 v (mem_filter.mp hv).1⟩

theorem prune_solo {f : ℕ} (A : Aux f) (d : ℕ)
    (M : Marks) (h : Legal A.h A.q M) : Solo d A.h A.q (prune A.h d A.T M) :=
  ⟨M,h,fun _ hx => (mem_filter.mp hx).2⟩

theorem prune_conflict {f d : ℕ} (A : Aux f) (hd : 2*d ≤ f+1) :
    Conflict A.h A.q (prune A.h d A.T A.red) (prune A.h d A.T A.blue) := by
  intro R B h
  have hlegal : Legal A.h A.q (fun j => R j ∪ B j) :=
    fun j hj => (card_union_le _ _).trans (h j hj)
  obtain ⟨x,hx,havoid⟩ := A.escape _ hlegal
  have hsum := A.colors x hx
  by_cases hr : d ≤ hits A.h A.red x
  · exact Or.inl ⟨x, mem_filter.mpr ⟨hx,hr⟩, fun j hj hm =>
      havoid j hj (mem_union_left _ hm)⟩
  · exact Or.inr ⟨x, mem_filter.mpr ⟨hx,by omega⟩, fun j hj hm =>
      havoid j hj (mem_union_right _ hm)⟩

/-- The two trees, with a common positive depth and positive shared quotas. -/
structure Pair (d : ℕ) where
  h : ℕ
  q : Quota
  T : Forest
  U : Forest
  depth : 0 < h
  pos : ∀ j < h, 0 < q j
  first : Tree h T
  second : Tree h U
  red : Solo d h q T
  blue : Solo d h q U
  conflict : Conflict h q T U

def extract {d : ℕ} (hd : 1 ≤ d) (A : Aux (2*d-1)) : Pair d where
  h := A.h
  q := A.q
  T := prune A.h d A.T A.red
  U := prune A.h d A.T A.blue
  depth := by have := A.height; omega
  pos := A.pos
  first := prune_tree A (by omega) A.red A.allRed
  second := prune_tree A (by omega) A.blue A.allBlue
  red := prune_solo A d A.red A.redOK
  blue := prune_solo A d A.blue A.blueOK
  conflict := prune_conflict A (by omega)

/-- Lemma 1 for every positive parameter, including the two solo
markings and the universal failure of every joint marking. -/
theorem competing_trees (d : ℕ) (hd : 1 ≤ d) : Nonempty (Pair d) :=
  ⟨extract hd (build (2*d-1))⟩

end
end MMS.Trees
