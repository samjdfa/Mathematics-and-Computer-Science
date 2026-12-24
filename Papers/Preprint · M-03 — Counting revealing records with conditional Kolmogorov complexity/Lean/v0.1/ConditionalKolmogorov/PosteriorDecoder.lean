import ConditionalKolmogorov.Tier
import ConditionalKolmogorov.Counting

namespace ConditionalKolmogorov

/-- A pair of likelihood numerators with the same positive denominator.
An unseen fair bit is represented by (1,1). -/
abbrev BitLikelihood := ℕ × ℕ

/-- UNCHECKED. The unnormalized posterior mass of a word under independent
bit channels. Length mismatches contribute zero. -/
def posteriorScore : List BitLikelihood → Str → ℕ
  | [], [] => 1
  | a :: as, b :: bs => (if b then a.2 else a.1) * posteriorScore as bs
  | _, _ => 0

/-- Enumeration in lexicographic order, before sorting by likelihood. -/
def posteriorWords : ℕ → List Str
  | 0 => [[]]
  | n + 1 => (posteriorWords n).map (List.cons false) ++ (posteriorWords n).map (List.cons true)

lemma mem_posteriorWords (n : ℕ) (b : Str) :
    b ∈ posteriorWords n ↔ b.length = n := by
  induction n generalizing b with
  | zero => cases b <;> simp [posteriorWords]
  | succ n ih =>
      cases b with
      | nil => simp [posteriorWords]
      | cons b bs => cases b <;> simp [posteriorWords, ih]

/-- Stable descending likelihood sort of the finite candidate list. -/
def insertByScore (score : Str → ℕ) (b : Str) : List Str → List Str
  | [] => [b]
  | x :: xs => if score x ≤ score b then b :: x :: xs else x :: insertByScore score b xs

def sortByScore (score : Str → ℕ) : List Str → List Str
  | [] => []
  | b :: bs => insertByScore score b (sortByScore score bs)

lemma insertByScore_perm (score : Str → ℕ) (b : Str) (l : List Str) :
    (insertByScore score b l).Perm (b :: l) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [insertByScore]
      split
      · exact List.Perm.refl _
      · exact (ih.cons x).trans (List.Perm.swap _ _ _)

lemma sortByScore_perm (score : Str → ℕ) (l : List Str) :
    (sortByScore score l).Perm l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      exact (insertByScore_perm score b (sortByScore score bs)).trans (ih.cons b)

lemma insertByScore_sorted (score : Str → ℕ) (b : Str) (l : List Str)
    (h : l.Pairwise fun x y => score y ≤ score x) :
    (insertByScore score b l).Pairwise fun x y => score y ≤ score x := by
  induction l with
  | nil => simp [insertByScore]
  | cons x xs ih =>
      obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp h
      simp only [insertByScore]
      split
      · rename_i hb
        exact List.pairwise_cons.mpr ⟨fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hb
          · exact (hx y hy).trans hb, h⟩
      · rename_i hb
        refine List.pairwise_cons.mpr ⟨?_, ih hxs⟩
        intro y hy
        rcases List.mem_cons.mp ((insertByScore_perm score b xs).mem_iff.mp hy) with rfl | hy
        · exact (lt_of_not_ge hb).le
        · exact hx y hy

lemma sortByScore_sorted (score : Str → ℕ) (l : List Str) :
    (sortByScore score l).Pairwise fun x y => score y ≤ score x := by
  induction l with
  | nil => simp [sortByScore]
  | cons b bs ih => exact insertByScore_sorted score b _ ih

/-- UNCHECKED. The finite interpreter for a decoded list of observation
likelihoods. It uses the exact integer scores, never a floating-point log. -/
def posteriorDecode (records : List BitLikelihood) (prog : Str) : Option Str :=
  decodeOrdered (sortByScore (posteriorScore records) (posteriorWords records.length)) prog

theorem posteriorDecode_at_rank (records : List BitLikelihood) (j : ℕ) (hj : 0 < j) :
    posteriorDecode records (codeOf j) =
      (sortByScore (posteriorScore records) (posteriorWords records.length))[j - 1]? :=
  decodeOrdered_codeOf _ _ hj

/-- UNCHECKED. The sum of the exact likelihood numerators factors over
independent bits. It is the normalizing constant of the posterior. -/
theorem posteriorScore_sum (r : List BitLikelihood) :
    ((posteriorWords r.length).map (posteriorScore r)).sum =
      (r.map (fun a => a.1 + a.2)).prod := by
  induction r with
  | nil => rfl
  | cons a r ih =>
      have hm (k : ℕ) (l : List ℕ) :
          (l.map (k * ·)).sum = k * l.sum := by
        induction l with
        | nil => simp
        | cons x xs hx => simp [hx,mul_add]
      simp only [List.length_cons, posteriorWords, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, posteriorScore, Bool.false_eq_true, if_false, if_true,
        List.map_cons, List.prod_cons]
      have hf (k : ℕ) :
          ((posteriorWords r.length).map (fun p => k * posteriorScore r p)).sum =
            k * (r.map (fun a => a.1 + a.2)).prod := by
        rw [← ih, ← hm]
        simp [List.map_map,Function.comp_def]
      rw [hf,hf,add_mul]

/-- UNCHECKED. Clearing the common positive denominator preserves exactly the
tie-inclusive comparison used by the posterior interpreter. -/
theorem posteriorScore_rank_iff (r : List BitLikelihood) (p q : Str) {Z : ℝ}
    (hZ : 0 < Z) :
    (posteriorScore r p : ℝ) / Z ≤ (posteriorScore r q : ℝ) / Z ↔
      posteriorScore r p ≤ posteriorScore r q := by
  rw [div_le_div_iff_of_pos_right hZ, Nat.cast_le]

/-- UNCHECKED. In an ordered posterior table the position of a decoded word
does not exceed the last position tied with its score. -/
theorem index_le_end_rank_of_sorted (score : Str → ℕ) (l : List Str)
    (hsorted : l.Pairwise fun p q => score q ≤ score p)
    (k : ℕ) (p : Str) (hget : l[k]? = some p) :
    k + 1 ≤ (l.filter fun q => score p ≤ score q).length := by
  induction l generalizing k with
  | nil => simp at hget
  | cons b bs ih =>
      obtain ⟨hb,hbs⟩ := List.pairwise_cons.mp hsorted
      cases k with
      | zero =>
          have he : b = p := by simpa using hget
          subst b
          simp
      | succ k =>
          have hget' : bs[k]? = some p := hget
          have hp : p ∈ bs := List.mem_of_getElem? hget'
          have he := hb p hp
          have hlen := ih hbs k hget'
          simpa [he, Nat.succ_eq_add_one] using Nat.succ_le_succ hlen

/-- The complete list of outputs on fair tapes of each of the two circuits
in a record. Entries repeat when different tapes produce the same output. -/
structure OutputTables where
  zeros : List Str
  ones : List Str

/-- UNCHECKED. Both likelihoods are written with denominator
`zeros.length * ones.length`, so even differently sized tape spaces use a
common denominator in the posterior rank calculation. -/
def observedLikelihood (T : OutputTables) (o : Str) : BitLikelihood :=
  (T.zeros.count o * T.ones.length, T.ones.count o * T.zeros.length)

theorem observedLikelihood_eq (T : OutputTables) (o : Str)
    (hz : 0 < T.zeros.length) (ho : 0 < T.ones.length) :
    let D : ℝ := T.zeros.length * T.ones.length
    (observedLikelihood T o).1 / D = (T.zeros.count o : ℝ) / T.zeros.length ∧
    (observedLikelihood T o).2 / D = (T.ones.count o : ℝ) / T.ones.length := by
  have hz' : (T.zeros.length : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hz)
  have ho' : (T.ones.length : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ho)
  dsimp [observedLikelihood]
  push_cast
  constructor <;> field_simp [hz',ho']

/-- A visible block may supply ordinary, independent, or decoded likelihoods.
The independent replacement and an unseen block both contribute no relative
weight; a determined bit has a one-point conditional law. -/
inductive PosteriorBit where
  | hidden
  | observed (T : OutputTables) (output : Str)
  | determined (b : Bool)

def posteriorBitLikelihood : PosteriorBit → BitLikelihood
  | .hidden => (1,1)
  | .observed T o => observedLikelihood T o
  | .determined b => if b then (0,1) else (1,0)

/-- UNCHECKED. The score interprets the visible records and the known
public layout as a finite likelihood product. -/
def decodeRecordPosterior (layout : List PosteriorBit) (p : Str) : Option Str :=
  posteriorDecode (layout.map posteriorBitLikelihood) p

lemma posteriorScore_hidden_prefix (r : List BitLikelihood) (b : Bool) (bs : Str) :
    posteriorScore ((1,1)::r) (b::bs) = posteriorScore r bs := by
  cases b <;> simp [posteriorScore]

lemma posteriorScore_determined_prefix (r : List BitLikelihood) (b a : Bool) (bs : Str) :
    posteriorScore (posteriorBitLikelihood (.determined a)::r) (b::bs) =
      if b = a then posteriorScore r bs else 0 := by
  cases a <;> cases b <;> simp [posteriorBitLikelihood,posteriorScore]

/-- UNCHECKED. A likelihood row gives the two masses in the posterior of
one fair label. Length mismatches still have zero mass. -/
def productPosterior : List BitLikelihood → Str → ℝ
  | [], [] => 1
  | a :: as, b :: bs =>
      (if b then (a.2 : ℝ) else a.1) / ((a.1 : ℝ)+a.2) * productPosterior as bs
  | _, _ => 0

theorem productPosterior_eq (r : List BitLikelihood) (b : Str) :
    productPosterior r b =
      (posteriorScore r b : ℝ) / ((r.map fun a => a.1+a.2).prod : ℕ) := by
  induction r generalizing b with
  | nil => cases b <;> simp [productPosterior,posteriorScore]
  | cons a r ih =>
      cases b with
      | nil => simp [productPosterior,posteriorScore]
      | cons b bs =>
          cases b <;>
            simp [productPosterior,posteriorScore,ih,Nat.cast_add,Nat.cast_mul,div_mul_div_comm]

theorem posteriorNormalizer_pos (r : List BitLikelihood)
    (h : ∀ a ∈ r, 0 < a.1+a.2) : 0 < (r.map fun a => a.1+a.2).prod := by
  induction r with
  | nil => simp
  | cons a r ih =>
      exact Nat.mul_pos (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- UNCHECKED. Product posterior masses sum to one on the complete word list. -/
theorem productPosterior_sum (r : List BitLikelihood)
    (h : ∀ a ∈ r, 0 < a.1+a.2) :
    ((posteriorWords r.length).map (productPosterior r)).sum = 1 := by
  let Z : ℝ := ((r.map fun a => a.1+a.2).prod : ℕ)
  have hZ : Z ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (posteriorNormalizer_pos r h))
  have hs (l : List Str) :
      (l.map (productPosterior r)).sum = ((l.map (posteriorScore r)).sum : ℝ)/Z := by
    induction l with
    | nil => simp
    | cons b bs ih =>
        simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih]
        rw [productPosterior_eq]
  rw [hs,posteriorScore_sum]
  exact div_self hZ

/-- UNCHECKED. A decoder program is obtained at a position at most the
tie-inclusive end rank, even when the scores are not distinct. -/
theorem posteriorDecode_has_position (r : List BitLikelihood) (b : Str)
    (hb : b.length = r.length) :
    ∃ j : ℕ, 0 < j ∧
      j ≤ ((posteriorWords r.length).filter fun a => posteriorScore r b ≤ posteriorScore r a).length ∧
      posteriorDecode r (codeOf j) = some b := by
  let l := sortByScore (posteriorScore r) (posteriorWords r.length)
  have hp : l.Perm (posteriorWords r.length) := sortByScore_perm _ _
  have hm : b ∈ l := hp.mem_iff.mpr ((mem_posteriorWords _ _).mpr hb)
  have hposition {a : Str} {xs : List Str} (ha : a ∈ xs) :
      ∃ k : ℕ, xs[k]? = some a := by
    induction xs with
    | nil => simp at ha
    | cons x xs ih =>
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨0,rfl⟩
        · obtain ⟨k,hk⟩ := ih ha
          exact ⟨k+1,hk⟩
  obtain ⟨k,hk⟩ := hposition hm
  have hf := (hp.filter (fun a => decide (posteriorScore r b ≤ posteriorScore r a))).length_eq
  have hle := index_le_end_rank_of_sorted _ l (sortByScore_sorted _ _) k b hk
  refine ⟨k+1, by omega, by rwa [hf] at hle, ?_⟩
  rw [posteriorDecode_at_rank _ _ (by omega), Nat.add_sub_cancel]
  exact hk

end ConditionalKolmogorov
