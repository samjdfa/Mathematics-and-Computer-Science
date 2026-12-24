import Lean
import Std

/-!
  MMS with extra copies — definitions and basic lemmas.
  Based on MMS-NoHeaders.tex, the version with the 58-agent example
  and denominator 444. This module uses Lean core and Std.
  See README.md for the proof map and MMS.Main for the final theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option warningAsError true

namespace MMS

abbrev Good := Nat
abbrev Bundle := List Good
abbrev Allocation := List Bundle
abbrev Valuation := Good → Int

-- All integer values are in units of a common positive denominator.
-- This is an exact representation of rational, additive valuations.

def worth (v : Valuation) : Bundle → Int
  | [] => 0
  | g :: gs => v g + worth v gs

def flatten : Allocation → Bundle
  | [] => []
  | b :: bs => b ++ flatten bs

def totalWorth (v : Valuation) : Allocation → Int
  | [] => 0
  | b :: bs => worth v b + totalWorth v bs

def repeated (t : Int) : Nat → Int
  | 0 => 0
  | k + 1 => t + repeated t k

def allAtLeast (v : Valuation) (t : Int) : Allocation → Bool
  | [] => true
  | b :: bs => decide (t ≤ worth v b) && allAtLeast v t bs

def IsPartition (n m : Nat) (p : Allocation) : Prop :=
  p.length = n ∧ List.Perm (flatten p) (List.range m)

def HasShare (n m : Nat) (v : Valuation) (t : Int) : Prop :=
  ∃ p : Allocation, IsPartition n m p ∧ allAtLeast v t p = true

def IsMMS (n m : Nat) (v : Valuation) (t : Int) : Prop :=
  HasShare n m v t ∧ ∀ u : Int, t < u → ¬ HasShare n m v u

-- An agent may not receive the same original good twice.
def validBundle (m : Nat) : Bundle → Bool
  | [] => true
  | g :: gs => decide (g < m) && !(gs.contains g) && validBundle m gs

def validAllocation (m : Nat) (p : Allocation) : Bool :=
  p.all (validBundle m)

-- Count occurrences beyond the first; unused goods cost zero.
def copyCost (m : Nat) (p : Allocation) : Nat :=
  ((List.range m).map fun g =>
    ((flatten p).filter fun x => x == g).length - 1).sum

-- First n1 bundles belong to group 1, the remaining ones to group 2.
def MeetsBoth (n1 n2 m : Nat) (v1 v2 : Valuation)
    (t : Int) (a1 a2 : Allocation) : Prop :=
  a1.length = n1 ∧ a2.length = n2 ∧
  validAllocation m (a1 ++ a2) = true ∧
  allAtLeast v1 t a1 = true ∧ allAtLeast v2 t a2 = true

theorem worth_append (v : Valuation) (a b : Bundle) :
    worth v (a ++ b) = worth v a + worth v b := by
  induction a with
  | nil => simp [worth]
  | cons x xs ih => simp [worth, ih, Int.add_assoc]

theorem worth_perm (v : Valuation) {a b : Bundle}
    (h : List.Perm a b) : worth v a = worth v b := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [worth, ih]
  | swap x y xs =>
      simp only [worth]
      omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem total_eq_flatten (v : Valuation) (p : Allocation) :
    totalWorth v p = worth v (flatten p) := by
  induction p with
  | nil => rfl
  | cons b bs ih => simp [totalWorth, flatten, worth_append, ih]

theorem allAtLeast_total (v : Valuation) (t : Int) (p : Allocation)
    (h : allAtLeast v t p = true) :
    repeated t p.length ≤ totalWorth v p := by
  induction p with
  | nil => simp [repeated, totalWorth]
  | cons b bs ih =>
      have hh : t ≤ worth v b ∧ allAtLeast v t bs = true := by
        simpa [allAtLeast] using h
      have hrest := ih hh.2
      have hhead := hh.1
      simp only [List.length_cons, repeated, totalWorth]
      omega

theorem repeated_mono (a b : Int) (h : a ≤ b) (k : Nat) :
    repeated a k ≤ repeated b k := by
  induction k with
  | zero => simp [repeated]
  | succ k ih =>
      simp only [repeated]
      omega

theorem repeated_strict (a b : Int) (k : Nat)
    (h : a < b) (hk : 0 < k) : repeated a k < repeated b k := by
  cases k with
  | zero => omega
  | succ k =>
      have hm := repeated_mono a b (by omega) k
      simp only [repeated]
      omega

-- A witnessing partition and the average prove the exact MMS.
theorem mms_from_average (v : Valuation) (n m : Nat) (t : Int)
    (hn : 0 < n)
    (htotal : worth v (List.range m) = repeated t n)
    (p : Allocation) (hp : IsPartition n m p)
    (hv : allAtLeast v t p = true) : IsMMS n m v t := by
  change HasShare n m v t ∧ ∀ u : Int, t < u → ¬ HasShare n m v u
  refine ⟨⟨p, hp, hv⟩, ?_⟩
  intro u hu hex
  obtain ⟨q, hq, hqu⟩ := hex
  have hlo := allAtLeast_total v u q hqu
  have hlen := hq.1
  have hperm := worth_perm v hq.2
  rw [hlen, total_eq_flatten, hperm, htotal] at hlo
  have hstrict := repeated_strict t u n hu hn
  omega

/- A small verified multiset checker. It lets the example certificates
   use decidable equality of lists of goods rather than an unproved
   assertion that all original goods occur exactly once. -/
def pullOne (x : Good) : Bundle → Option Bundle
  | [] => none
  | y :: ys =>
      if x = y then some ys else
        (pullOne x ys).map (fun zs => y :: zs)

def sameBag : Bundle → Bundle → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys =>
      match pullOne x ys with
      | none => false
      | some zs => sameBag xs zs

theorem perm_self (xs : Bundle) : List.Perm xs xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact List.Perm.cons x ih

theorem pullOne_sound (x : Good) (xs r : Bundle)
    (h : pullOne x xs = some r) : List.Perm (x :: r) xs := by
  induction xs generalizing r with
  | nil => simp [pullOne] at h
  | cons y ys ih =>
      by_cases hy : x = y
      · subst y
        simp [pullOne] at h
        subst r
        exact perm_self _
      · cases he : pullOne x ys with
        | none => simp [pullOne, hy, he] at h
        | some zs =>
            simp [pullOne, hy, he] at h
            subst r
            exact List.Perm.trans (List.Perm.swap y x zs)
              (List.Perm.cons y (ih zs he))

theorem sameBag_sound (xs ys : Bundle) (h : sameBag xs ys = true) :
    List.Perm xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact List.Perm.nil
      | cons y ys => simp [sameBag] at h
  | cons x xs ih =>
      cases he : pullOne x ys with
      | none => simp [sameBag, he] at h
      | some zs =>
          have hh : sameBag xs zs = true := by
            simpa [sameBag, he] using h
          exact List.Perm.trans (List.Perm.cons x (ih zs hh))
            (pullOne_sound x ys zs he)

theorem partition_of_check (n m : Nat) (p : Allocation)
    (hsize : p.length = n)
    (hbag : sameBag (flatten p) (List.range m) = true) :
    IsPartition n m p :=
  ⟨hsize, sameBag_sound _ _ hbag⟩

-- Exact score and label calculation with eta = 1/100.
-- Whole share = 1200 F, so no floating-point arithmetic is involved.
def scaledValue (F label score : Int) : Int :=
  400 * F + 4 * F * (3 * label - 19) + 3 * score

-- List of all possible sorted label triples of sum 19, with repetitions.
def labels : List Nat := [0,1,2,5,8,10,11,12,14,16]

def labelTriples : List (List Nat) :=
  labels.flatMap fun a =>
    labels.flatMap fun b =>
      (labels.filter fun c => decide (a ≤ b ∧ b ≤ c ∧ a+b+c = 19)).map
        (fun c => [a,b,c])

theorem exact_label_forms :
    labelTriples =
      [[0,5,14], [0,8,11], [1,2,16], [1,8,10], [2,5,12]] := by decide

-- A single-entry threshold-count identity (half-open crossing interval).
def indicator (p : Bool) : Int := if p then 1 else 0

theorem crossing_count (r tau u : Int) (h : 0 ≤ tau) :
    indicator (decide (r-tau ≤ u)) - indicator (decide (r ≤ u)) =
      indicator (decide (r-tau ≤ u ∧ u < r)) := by
  by_cases ha : r ≤ u
  · have hb : r-tau ≤ u := by omega
    have hc : ¬ (u < r) := by omega
    simp [indicator, ha, hb, hc]
  · by_cases hb : r-tau ≤ u
    · have hc : u < r := by omega
      simp [indicator, ha, hb, hc]
    · simp [indicator, ha, hb]

-- A crossing interval of length lambda cannot hit two points
-- whose separation is at least lambda.
theorem crossing_gap (x y a lam : Int)
    (hgap : x + lam ≤ y) (hleft : a ≤ x) (hright : y < a + lam) :
    False := by omega

-- The two four-vertex toy trees. p1,p2 count marks on the two parents;
-- a,b,c,e count marks on their respective leaves.
theorem toy_tree_conflict (p1 p2 a b c e : Nat)
    (hparent : p1+p2 ≤ 1) (hleaf : a+b+c+e ≤ 1) :
    p1+a = 0 ∨ p1+b = 0 ∨ p2+c = 0 ∨ p2+e = 0 := by omega

-- Marking the non-root parent alone solves either toy tree.
theorem toy_tree_alone : (1:Nat)+0 ≥ 1 ∧ (1:Nat)+0 ≥ 1 := by decide

/- General integer arithmetic of the paper. The hypotheses here are
   the combinatorial estimates, not assumptions of the final theorem.
   The next development stage must derive them from arbitrary allocations. -/
theorem discard_bound (n c big excess dup : Int)
    (hb : big ≤ c) (he : excess ≤ 16*c + 19*big) (hd : dup ≤ c) :
    n - 37*c ≤ n-big-excess-dup := by omega

theorem scarce_best_count (d missing used left : Int)
    (hused : d-missing ≤ used) (hpool : used+left ≤ d) :
    left ≤ missing := by omega

theorem first_prefix (earlier d qs qo forced : Int)
    (h : earlier+d-qs-earlier-qo ≤ forced) :
    d-(qs+qo) ≤ forced := by omega

theorem second_prefix (earlier d qs qo forced : Int)
    (h : earlier+2*d-qs-earlier-qo-d ≤ forced) :
    d-(qs+qo) ≤ forced := by omega

theorem three_counts (J Rq w z y ww cap : Int)
    (hz : J-Rq ≤ z) (hy : J-Rq ≤ y)
    (hw : J-Rq-w ≤ ww) (hcap : z+y+ww ≤ cap) :
    3*J-3*Rq-w ≤ cap := by omega

theorem loss_budget (R q w c : Int)
    (hr : 1 ≤ R) (hw : 0 ≤ w) (hloss : q+w ≤ 37*c) :
    3*(R*q)+w ≤ 111*(R*c) := by
  have hR : 0 ≤ R := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right hr hw
  have h2 := Int.mul_le_mul_of_nonneg_left hloss hR
  rw [Int.one_mul] at h1
  rw [Int.mul_add] at h2
  have h3 : R * (37*c) = 37*(R*c) := by
    rw [← Int.mul_assoc, Int.mul_comm R 37, Int.mul_assoc]
  rw [h3] at h2
  have h4 : R*w = w*R := Int.mul_comm _ _
  omega

theorem necessary_linear (J t Rq Rc w cap : Int)
    (hforced : 3*J-3*Rq-w ≤ cap)
    (hcap : 2*cap ≤ 5*J+t+1)
    (hloss : 3*Rq+w ≤ 111*Rc) :
    J-222*Rc ≤ t+1 := by omega

theorem necessary_budget (R d t c q w z y ww cap : Int)
    (hr : 1 ≤ R) (hw : 0 ≤ w) (hql : q+w ≤ 37*c)
    (hz : R*d-R*q ≤ z) (hy : R*d-R*q ≤ y)
    (hww : R*d-R*q-w ≤ ww)
    (hrec : z+y+ww ≤ cap)
    (hcap : 2*cap ≤ 5*(R*d)+t+1) :
    R*(d-222*c) ≤ t+1 := by
  have h := necessary_linear (R*d) t (R*q) (R*c) w cap
    (three_counts (R*d) (R*q) w z y ww cap hz hy hww hrec)
    hcap (loss_budget R q w c hr hw hql)
  have heq : R*(222*c) = 222*(R*c) := by
    rw [← Int.mul_assoc, Int.mul_comm R 222, Int.mul_assoc]
  rw [Int.mul_sub, heq]
  exact h

theorem budget_elimination (R d t c : Int)
    (ht : 0 ≤ t) (hr : t+1 < R)
    (h : R*(d-222*c) ≤ t+1) : d ≤ 222*c := by
  by_cases hg : d ≤ 222*c
  · exact hg
  · have hd : 1 ≤ d-222*c := by omega
    have hR : 0 ≤ R := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hd hR
    rw [Int.mul_one] at hm
    omega

theorem choose_d (L : Nat) (hL : 6 ≤ L) :
    2 ≤ (L-2)/2 ∧ L-3 ≤ 2*((L-2)/2) ∧ 2*((L-2)/2)+1 < L := by omega

theorem final_constant (L d c : Nat)
    (hd : L-3 ≤ 2*d) (hc : d ≤ 222*c) :
    L-3 ≤ 444*c := by omega

theorem ordinal_budget (L h c : Nat)
    (hmain : L-3 ≤ 444*(c+3*h)) (hsmall : 1332*h < L-3) :
    0 < c := by omega

theorem shortfall_count (L k : Nat)
    (hmain : L-3 ≤ 444*(3*k)) : L-3 ≤ 1332*k := by omega

-- The theorem target is specified exactly with integer-scaled rational
-- valuations and a rational tolerance a/b. It is proved as MMS.main.
-- Tower(k) characterizes the real iterated-log thresholds for integer n.
def tower : Nat → Nat
  | 0 => 1
  | k+1 => 2^(tower k)

def LogStarSpec (n L : Nat) : Prop :=
  n ≤ tower L ∧ ∀ k : Nat, k < L → tower k < n

def CloseToThird (v : Valuation) (m a b : Nat) (s : Int) : Prop :=
  ∀ g : Good, g < m →
    0 < v g ∧
    -(3*s*(Int.ofNat a)) < (Int.ofNat b)*(3*v g-s) ∧
    (Int.ofNat b)*(3*v g-s) < 3*s*(Int.ofNat a)

def ExactTriples (n m : Nat) (v : Valuation) (s : Int) : Prop :=
  ∃ p : Allocation, IsPartition n m p ∧
    (p.all fun x => decide (x.length = 3 ∧ worth v x = s)) = true

def MainTheoremTarget : Prop :=
  ∀ n L a b : Nat, 6 ≤ L → LogStarSpec n L → 0 < a → 0 < b →
    ∃ (s : Int) (v1 v2 : Valuation),
      0 < s ∧ CloseToThird v1 (3*n) a b s ∧
      CloseToThird v2 (3*n) a b s ∧
      ExactTriples n (3*n) v1 s ∧ ExactTriples n (3*n) v2 s ∧
      IsMMS n (3*n) v1 s ∧ IsMMS n (3*n) v2 s ∧
      ∀ a1 a2 : Allocation,
        MeetsBoth (n/2) (n-n/2) (3*n) v1 v2 s a1 a2 →
        L-3 ≤ 444 * copyCost (3*n) (a1 ++ a2)


end MMS
