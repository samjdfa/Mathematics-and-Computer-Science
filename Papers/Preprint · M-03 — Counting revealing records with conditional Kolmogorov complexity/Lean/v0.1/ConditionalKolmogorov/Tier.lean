/-
Description length at a fixed view (M-03, manuscript §3.1, Lemma `lem:tier`).

"Break ties lexicographically.  To specify the target at position `j ≥ 1`, give
the binary expansion of `j` without its leading one.  Its length is
`⌊log j⌋`.  A fixed interpreter restores the one, computes the ordered list,
and prints entry `j`.  Since `j ≤ E_v(b)`, this proves the upper bound."

"Call an outcome bad if its complexity falls below its log end rank minus `t`.
In a prefix ending at a complete probability class, write `r` for the prefix
size.  Every bad outcome in it has a program shorter than `log r − t`.  There
are at most `2^{1−t} r` such programs ...  The bad probability is therefore at
most `2^{1−t}`."

Here the view `v` is fixed and its posterior is given as a finite set `S` with
rational weights summing to one.  The end rank of `b` is
`E b = |{z ∈ S : w z ≥ w b}|`.  An outcome is *bad* when some program prints it
with `2 ^ (|p| + t + 1) ≤ E b`, which is `|p| < ⌊log₂ E b⌋ − t`.
`tier_tail` proves the total weight of the bad outcomes is at most `2^{-t}`
(the manuscript's `2^{1−t}`).

The interpreter is not constructed: `C_le_blog_of_indexed` isolates what the
coding argument needs from it.

STATUS: UNCHECKED — this file has not been compiled (the session has no shell).
-/
import Mathlib
import ConditionalKolmogorov.Model
import ConditionalKolmogorov.Counting

namespace ConditionalKolmogorov

open scoped Classical

/-! ### Binary length -/

/-- `⌊log₂ j⌋` for `j ≥ 1` (and `0` for `j = 0`), by recursion. -/
def blog : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | j + 2 => blog ((j + 2) / 2) + 1

lemma pow_blog_le : ∀ j : ℕ, 0 < j → 2 ^ blog j ≤ j ∧ j < 2 ^ (blog j + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => intro h; exact absurd h (by decide)
    | 1 => intro _; simp [blog]
    | k + 2 =>
        intro _
        have hlt : (k + 2) / 2 < k + 2 := by omega
        have hdm := Nat.div_add_mod (k + 2) 2
        have hmod : (k + 2) % 2 < 2 := Nat.mod_lt _ (by decide)
        obtain ⟨h1, h2⟩ := ih ((k + 2) / 2) hlt (by omega)
        show 2 ^ (blog ((k + 2) / 2) + 1) ≤ k + 2 ∧ k + 2 < 2 ^ (blog ((k + 2) / 2) + 1 + 1)
        rw [pow_succ, pow_succ]
        constructor
        · exact le_trans (Nat.mul_le_mul h1 (Nat.le_refl 2)) (by omega)
        · calc k + 2 ≤ 2 * ((k + 2) / 2) + 1 := by omega
            _ < 2 * 2 ^ (blog ((k + 2) / 2) + 1) := Nat.mul_lt_mul_of_pos_left h2 (by decide)
            _ = 2 ^ (blog ((k + 2) / 2) + 1) * 2 := by ring

lemma blog_eq_log2 (j : ℕ) : blog j = Nat.log2 j := by
  match j with
  | 0 => rfl
  | k + 1 =>
      exact Nat.log2_unique (pow_blog_le (k + 1) (by omega)).1
        (pow_blog_le (k + 1) (by omega)).2

/-- `2 ^ a ≤ r` for `r ≥ 1` exactly when `a ≤ ⌊log₂ r⌋`. -/
lemma pow_le_iff_le_blog {a r : ℕ} (hr : 0 < r) : 2 ^ a ≤ r ↔ a ≤ blog r := by
  obtain ⟨h1, h2⟩ := pow_blog_le r hr
  rw [pow_succ] at h2
  constructor
  · intro h
    by_contra hcon
    have hlt : blog r < a := by omega
    exact h2 (le_trans (Nat.pow_le_pow_left (by decide) hlt.le) h)
  · intro h
    exact le_trans (Nat.pow_le_pow_left (by decide) h) h1

/-! ### The coding half of Lemma `lem:tier` -/

/-- The binary expansion of `j` without its leading one. -/
def codeOf : ℕ → Str
  | 0 => []
  | 1 => []
  | j + 2 => (codeOf ((j + 2) / 2)).append [(j + 2) % 2 == 1]

lemma length_codeOf : ∀ j : ℕ, (codeOf j).length = blog j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
        rw [codeOf, blog, List.length_append]
        change (codeOf ((k + 2) / 2)).length + 1 = blog ((k + 2) / 2) + 1
        rw [ih ((k + 2) / 2) (by omega)]

/-- UNCHECKED. Restore the omitted leading one and read the remaining bits
from most to least significant. -/
def decodeRank (p : Str) : ℕ :=
  p.foldl (fun n b => 2 * n + if b then 1 else 0) 1

lemma decodeRank_codeOf (j : ℕ) (hj : 0 < j) : decodeRank (codeOf j) = j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      match j with
      | 0 => omega
      | 1 => rfl
      | k + 2 =>
          rw [codeOf, decodeRank, List.foldl_append]
          change 2 * decodeRank (codeOf ((k + 2) / 2)) +
            (if ((k + 2) % 2 == 1) then 1 else 0) = k + 2
          rw [ih _ (by omega) (by omega)]
          by_cases h : (k + 2) % 2 = 1
          · simp only [h, beq_self_eq_true, if_true]
            omega
          · have hzero : (k + 2) % 2 = 0 := by omega
            simp only [hzero, show ((0 : ℕ) == 1) = false by decide, if_false]
            omega

/-- UNCHECKED. A decoder for the one-based ranks of a supplied ordered list. -/
def decodeOrdered (order : List Str) (p : Str) : Option Str :=
  order[decodeRank p - 1]?

lemma decodeOrdered_codeOf (order : List Str) (j : ℕ) (hj : 0 < j) :
    decodeOrdered order (codeOf j) = order[j - 1]? := by
  rw [decodeOrdered, decodeRank_codeOf j hj]

/-- **Description length at a fixed view**, coding half: if a fixed computable
interpreter prints `b` from the number `j` (written without its leading one) and
the view, then `C(b | v) ≤ ⌊log j⌋ + c` with `c` independent of `j`, `v`, `b`. -/
theorem C_le_blog_of_indexed (U : OptimalComputer) (d : Str → Str → Option Str)
    (hd : Computable₂ d) : ∃ c : ℕ, ∀ (j : ℕ) (v b : Str),
      d (codeOf j) v = some b → C U.run b v ≤ blog j + c := by
  obtain ⟨c, hc⟩ := U.simulate d hd
  refine ⟨c, fun j v b h => ?_⟩
  obtain ⟨p', hp', hlen⟩ := hc (codeOf j) v b h
  refine le_trans (C_le p' hp') (le_trans hlen ?_)
  rw [length_codeOf]
  omega

/-! ### Short descriptions are few -/

/-- Outcomes that are all printed by programs `p` with `2 ^ (|p| + t + 1) ≤ r`
(that is, `|p| < ⌊log₂ r⌋ − t`) number at most `r / 2^t`. -/
lemma card_le_of_short_desc (run : Str → Str → Option Str) (v : Str) (t r : ℕ) (hr : 0 < r)
    (T : Finset Str)
    (hT : ∀ b ∈ T, ∃ p, 2 ^ (p.length + t + 1) ≤ r ∧ run p v = some b) :
    (T.card : ℚ) ≤ (r : ℚ) / 2 ^ t := by
  classical
  by_cases hT0 : T.Nonempty
  · obtain ⟨b₀,hb₀⟩ := hT0
    choose p hp hrun using fun b : ↥T => hT b b.2
    have htb : t+1 ≤ blog r := by
      have he := (pow_le_iff_le_blog hr).mp (hp ⟨b₀,hb₀⟩)
      omega
    have hshort (b : ↥T) : p b ∈ shortOf (blog r-t) := by
      have he := (pow_le_iff_le_blog hr).mp (hp b)
      rw [mem_shortOf]
      omega
    have hinj : Function.Injective p := by
      intro a b he
      apply Subtype.ext
      exact Option.some.inj ((hrun a).symm.trans (he ▸ hrun b))
    have hcount : T.card ≤ (shortOf (blog r-t)).card := by
      have hc := Finset.card_le_card (s := (Finset.univ : Finset ↥T).image p)
        (t := shortOf (blog r-t)) (fun b hb => by
          obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
          exact hshort a)
      simpa [Finset.card_image_of_injective _ hinj] using hc
    have hpow : (2 ^ (blog r-t) : ℚ)*2^t = 2^blog r := by
      rw [← pow_add,Nat.sub_add_cancel (by omega)]
    have hb : (2 ^ (blog r-t) : ℚ) ≤ (r : ℚ)/2^t := by
      apply (le_div_iff₀ (by positivity : (0:ℚ) < 2^t)).mpr
      rw [hpow]
      exact_mod_cast (pow_blog_le r hr).1
    exact (show (T.card : ℚ) ≤ 2^(blog r-t) by
      exact_mod_cast (hcount.trans (card_shortOf _).le)).trans hb
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT0]
    positivity

/-! ### The tail of Lemma `lem:tier` -/

/-- The bad outcomes of a posterior `w` on `S`: printed by some program `p`
with `2 ^ (|p| + t + 1)` at most their end rank. -/
def badSet (run : Str → Str → Option Str) (v : Str) (t : ℕ) (S : Finset Str)
    (w : Str → ℚ) : Finset Str :=
  S.filter (fun b => ∃ p, 2 ^ (p.length + t + 1) ≤ (S.filter fun z => w z ≥ w b).card ∧
    run p v = some b)

/-- UNCHECKED. Summation over probability classes, expressed as induction
by removing the minimum class after subtracting its mass from every atom.
The remaining prefixes of positive residual mass keep their cardinalities. -/
theorem weighted_prefix_mass (S T : Finset Str) (w : Str → ℚ) (ρ : ℚ)
    (hT : T ⊆ S) (hw : ∀ b ∈ S, 0 ≤ w b)
    (hp : ∀ b ∈ S, ((T.filter fun z => w b ≤ w z).card : ℚ) ≤
      ρ*(S.filter fun z => w b ≤ w z).card) :
    (∑ b ∈ T, w b) ≤ ρ*(∑ b ∈ S, w b) := by
  classical
  induction S using Finset.strong_induction_on generalizing T w with
  | h S ih =>
      by_cases hS : S.Nonempty
      · let μ := (S.image w).min' (hS.image w)
        have hμ : ∃ b ∈ S, w b = μ :=
          Finset.mem_image.mp (Finset.min'_mem _ _)
        obtain ⟨b,hb,hbμ⟩ := hμ
        have hmin (z : Str) (hz : z ∈ S) : μ ≤ w z :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem w hz)
        have hμ₀ : 0 ≤ μ := hbμ ▸ hw b hb
        let S' := S.filter fun z => μ < w z
        let T' := T.filter fun z => μ < w z
        let w' (z : Str) := w z-μ
        have hsub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _,fun h => by
            have hh : b ∈ S' := h.symm ▸ hb
            exact (lt_irrefl μ) (by simpa [S',hbμ] using (Finset.mem_filter.mp hh).2)⟩
        have hT' : T' ⊆ S' := fun z hz => Finset.mem_filter.mpr
          ⟨hT (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩
        have hp' (z : Str) (hz : z ∈ S') :
            ((T'.filter fun x => w' z ≤ w' x).card : ℚ) ≤
              ρ*(S'.filter fun x => w' z ≤ w' x).card := by
          have hEq (U : Finset Str) :
              (U.filter (fun x => μ < w x)).filter (fun x => w' z ≤ w' x) =
                U.filter fun x => w z ≤ w x := by
            ext x
            have hlt := (Finset.mem_filter.mp hz).2
            simp only [Finset.mem_filter,w',sub_le_sub_iff_right]
            exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hlt.trans_le h.2⟩,h.2⟩⟩
          rw [hEq T,hEq S]
          exact hp z (Finset.mem_filter.mp hz).1
        have hind := ih S' hsub T' w' hT'
          (fun z hz => sub_nonneg.mpr (Finset.mem_filter.mp hz).2.le) hp'
        have hwhole : (T.card : ℚ) ≤ ρ*S.card := by
          have h := hp b hb
          have he (U : Finset Str) (hU : U ⊆ S) : U.filter (fun z => w b ≤ w z) = U := by
            exact Finset.filter_eq_self.mpr (fun z hz => by rw [hbμ]; exact hmin z (hU hz))
          rw [he T hT,he S (Subset.rfl)] at h
          exact h
        have hj (U : Finset Str) (hU : U ⊆ S) :
            (∑ z ∈ U, w z) =
              (U.card : ℚ)*μ+∑ z ∈ U.filter (fun z => μ < w z), w' z := by
          have hz (z : Str) (hz : z ∈ U) :
              w z = μ+(if μ < w z then w' z else 0) := by
            split
            · dsimp [w']; ring
            · rename_i h
              rw [le_antisymm (le_of_not_gt h) (hmin z (hU hz)),add_zero]
          simp only [Finset.sum_congr rfl hz,Finset.sum_add_distrib,Finset.sum_const,
            nsmul_eq_mul,Finset.sum_filter]
        rw [hj T hT,hj S (Subset.rfl),mul_add,← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hwhole hμ₀) hind
      · have he := Finset.not_nonempty_iff_eq_empty.mp hS
        have ht : T = ∅ := Finset.eq_empty_of_subset_empty (he ▸ hT)
        simp [he,ht]

/-- UNCHECKED. The tier tail from the manuscript's complete-prefix
argument. The strict cutoff uses the integer floor of the logarithm. -/
theorem tier_tail (run : Str → Str → Option Str) (v : Str) (t : ℕ) (S : Finset Str)
    (w : Str → ℚ) (hw0 : ∀ b ∈ S, 0 ≤ w b) (hw1 : ∑ b ∈ S, w b = 1) :
    (∑ b ∈ badSet run v t S w, w b) ≤ (1 : ℚ) / 2 ^ t := by
  classical
  let T := badSet run v t S w
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hp (b : Str) (hb : b ∈ S) :
      ((T.filter fun z => w b ≤ w z).card : ℚ) ≤
        ((1:ℚ)/2^t)*(S.filter fun z => w b ≤ w z).card := by
    let P := S.filter fun z => w b ≤ w z
    have hP : 0 < P.card := Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,le_rfl⟩⟩
    have hs (z : Str) (hz : z ∈ T.filter fun z => w b ≤ w z) :
        ∃ p, 2^(p.length+t+1) ≤ P.card ∧ run p v = some z := by
      obtain ⟨hzT,hzb⟩ := Finset.mem_filter.mp hz
      obtain ⟨_,p,hpr,hr⟩ := Finset.mem_filter.mp hzT
      have hsub : (S.filter fun a => w z ≤ w a) ⊆ P := fun a ha =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,hzb.trans (Finset.mem_filter.mp ha).2⟩
      exact ⟨p,hpr.trans (Finset.card_le_card hsub),hr⟩
    simpa [P,div_eq_mul_inv,mul_comm] using card_le_of_short_desc run v t P.card hP _ hs
  simpa [hw1] using weighted_prefix_mass S T w (1/2^t) hTS hw0 hp

end ConditionalKolmogorov
