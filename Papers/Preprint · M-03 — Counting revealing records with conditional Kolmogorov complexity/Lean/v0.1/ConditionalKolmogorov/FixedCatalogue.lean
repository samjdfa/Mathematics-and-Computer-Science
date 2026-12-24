import ConditionalKolmogorov.Tier

namespace ConditionalKolmogorov

/-- UNCHECKED. Lexicographic catalogue of words of length n with exactly k
ones, in increasing order with false before true. -/
def fixedWords : ℕ → ℕ → List Str
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (fixedWords n 0).map (List.cons false)
  | n + 1, k + 1 =>
      (fixedWords n (k + 1)).map (List.cons false) ++
        (fixedWords n k).map (List.cons true)

lemma length_fixedWords (n k : ℕ) : (fixedWords n k).length = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [fixedWords]
  | succ n ih =>
      cases k with
      | zero => simp [fixedWords, ih]
      | succ k => simp [fixedWords, ih, Nat.choose_succ_succ, add_comm]

/-- UNCHECKED. The enumerator lists exactly the membership strings of the
specified cardinality. -/
lemma mem_fixedWords (n k : ℕ) (p : Str) :
    p ∈ fixedWords n k ↔ p.length = n ∧ p.count true = k := by
  induction n generalizing k p with
  | zero =>
      cases p <;> cases k <;> simp [fixedWords]
  | succ n ih =>
      cases p with
      | nil => cases k <;> simp [fixedWords]
      | cons b p =>
          cases b <;> cases k <;> simp [fixedWords, ih, List.count_cons]

lemma fixedWords_nodup (n k : ℕ) : (fixedWords n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [fixedWords]
  | succ n ih =>
      have hc (b : Bool) : Function.Injective (List.cons b : Str → Str) :=
        fun _ _ he => (List.cons.inj he).2
      cases k with
      | zero => exact (ih 0).map (hc false)
      | succ k =>
          rw [fixedWords, List.nodup_append]
          refine ⟨(ih (k + 1)).map (hc false), (ih k).map (hc true), ?_⟩
          intro p hp hq
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
          obtain ⟨b, _, hb⟩ := List.mem_map.mp hq
          exact Bool.noConfusion (List.cons.inj hb).1

/-- UNCHECKED. A direct lexicographic index lookup, with the list length as
the sentinel for a name absent from the list. -/
def nameIndex (name : Str) : List Str → ℕ
  | [] => 0
  | x :: xs => if x = name then 0 else nameIndex name xs + 1

private lemma mem_of_getOptional {xs : List Str} {i : ℕ} {name : Str}
    (h : xs[i]? = some name) : name ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
      cases i with
      | zero => simpa using h.symm
      | succ i => exact List.mem_cons_of_mem _ (ih h)

lemma nameIndex_eq_of_getOptional {xs : List Str} (hnd : xs.Nodup)
    {i : ℕ} {name : Str} (he : xs[i]? = some name) : nameIndex name xs = i := by
  induction xs generalizing i with
  | nil => simp at he
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      cases i with
      | zero =>
          have heq : x = name := by simpa using he
          simp [nameIndex, heq]
      | succ i =>
          have he' : xs[i]? = some name := he
          have hne : x ≠ name := fun h => hx (h.symm ▸ mem_of_getOptional he')
          simp [nameIndex, hne, ih hxs he']

/-- UNCHECKED. Recover the first `b` bits from a fixed-size name by its
position among equal-weight words. The leading one is dropped by `codeOf`. -/
def decodeFixedName (b : ℕ) (name : Str) : Option Str :=
  let rank := nameIndex name (fixedWords name.length (name.count true))
  if rank < 2 ^ b then some (codeOf (2 ^ b + rank)) else none

lemma decodeFixedName_length {b : ℕ} {name p : Str} (h : decodeFixedName b name = some p) :
    p.length = b := by
  unfold decodeFixedName at h
  split at h
  · rename_i hr
    injection h with he
    rw [← he, length_codeOf, blog_eq_log2]
    apply Nat.log2_unique
    · omega
    · rw [pow_succ]
      omega
  · simp at h

/-- UNCHECKED. The number encoded by a decoded fixed-size name is its
zero-based catalogue position after restoring the leading one. -/
lemma decodeFixedName_rank {b : ℕ} {name p : Str} (h : decodeFixedName b name = some p) :
    decodeRank p = 2 ^ b + nameIndex name (fixedWords name.length (name.count true)) := by
  unfold decodeFixedName at h
  split at h
  · injection h with he
    rw [← he, decodeRank_codeOf]
    positivity
  · simp at h

/-- UNCHECKED. Every position in the first power-of-two segment of the
fixed-size catalogue decodes to the corresponding index code. -/
theorem decodeFixedName_at_position {q k b i : ℕ} {name : Str}
    (hget : (fixedWords q k)[i]? = some name) (hi : i < 2 ^ b) :
    decodeFixedName b name = some (codeOf (2 ^ b + i)) := by
  have hm := (mem_fixedWords q k name).mp (mem_of_getOptional hget)
  have hindex := nameIndex_eq_of_getOptional (fixedWords_nodup q k) hget
  simp [decodeFixedName, hm.1, hm.2, hindex, hi]

private def rankFrom (n : ℕ) (p : Str) : ℕ :=
  p.foldl (fun a b => 2 * a + if b then 1 else 0) n

private lemma rankFrom_bounds (p : Str) (n : ℕ) :
    2 ^ p.length * n ≤ rankFrom n p ∧ rankFrom n p < 2 ^ p.length * (n + 1) := by
  induction p generalizing n with
  | nil => simp [rankFrom]
  | cons b p ih =>
      let m := 2 * n + if b then 1 else 0
      obtain ⟨hl, hu⟩ := ih m
      have hm₁ : 2 * n ≤ m := by dsimp [m]; omega
      have hm₂ : m + 1 ≤ 2 * (n + 1) := by dsimp [m]; cases b <;> simp <;> omega
      change 2 ^ (p.length + 1) * n ≤ rankFrom m p ∧
        rankFrom m p < 2 ^ (p.length + 1) * (n + 1)
      rw [pow_succ, mul_assoc, mul_assoc]
      exact ⟨(Nat.mul_le_mul_left _ hm₁).trans hl,
        hu.trans_le (Nat.mul_le_mul_left _ hm₂)⟩

private lemma rankFrom_injective_length {p q : Str} {a b : ℕ}
    (hlen : p.length = q.length) (he : rankFrom a p = rankFrom b q) :
    a = b ∧ p = q := by
  have hab : a = b := by
    obtain ⟨hp₁, hp₂⟩ := rankFrom_bounds p a
    obtain ⟨hq₁, hq₂⟩ := rankFrom_bounds q b
    rw [← hlen, ← he] at hq₁ hq₂
    rcases lt_trichotomy a b with h | h | h
    · have hm := Nat.mul_le_mul_left (2 ^ p.length) (Nat.succ_le_of_lt h)
      omega
    · exact h
    · have hm := Nat.mul_le_mul_left (2 ^ p.length) (Nat.succ_le_of_lt h)
      omega
  induction p generalizing q a b with
  | nil => exact ⟨hab, (List.length_eq_zero_iff.mp hlen.symm).symm⟩
  | cons u p ih =>
      cases q with
      | nil => simp at hlen
      | cons v q =>
          have hlen' : p.length = q.length := by simpa using hlen
          have he' : rankFrom (2 * a + if u then 1 else 0) p =
              rankFrom (2 * b + if v then 1 else 0) q := he
          have hab' : (2 * a + if u then 1 else 0) = (2 * b + if v then 1 else 0) := by
            obtain ⟨hL, hU⟩ := rankFrom_bounds p (2 * a + if u then 1 else 0)
            obtain ⟨hL', hU'⟩ := rankFrom_bounds q (2 * b + if v then 1 else 0)
            rw [← hlen', ← he'] at hL' hU'
            by_contra hn
            rcases lt_or_gt_of_ne hn with hlt | hlt
            · have := Nat.mul_le_mul_left (2 ^ p.length) (Nat.succ_le_of_lt hlt)
              omega
            · have := Nat.mul_le_mul_left (2 ^ p.length) (Nat.succ_le_of_lt hlt)
              omega
          obtain ⟨_, hpq⟩ := ih hlen' he' hab'
          have huv : u = v := by cases u <;> cases v <;> simp_all <;> omega
          exact ⟨hab, by rw [huv, hpq]⟩

/-- UNCHECKED. Restoring the leading one and re-encoding gives exactly the
original tape. -/
theorem codeOf_decodeRank (p : Str) : codeOf (decodeRank p) = p := by
  obtain ⟨hl, hu⟩ := rankFrom_bounds p 1
  change 2 ^ p.length * 1 ≤ decodeRank p at hl
  change decodeRank p < 2 ^ p.length * (1 + 1) at hu
  have hpos : 0 < decodeRank p := by
    have h : 0 < (2 : ℕ) ^ p.length := by positivity
    omega
  have hlen : (codeOf (decodeRank p)).length = p.length := by
    rw [length_codeOf, blog_eq_log2]
    exact Nat.log2_unique (by omega) (by rwa [pow_succ])
  have he : rankFrom 1 (codeOf (decodeRank p)) = rankFrom 1 p :=
    decodeRank_codeOf _ hpos
  exact (rankFrom_injective_length hlen he).2

/-- UNCHECKED. Every prefix fits in a fixed-size catalogue with at least
`2^b` names and is recovered by the stated lexicographic decoder. -/
theorem fixed_catalogue_spells (q k : ℕ) (p : Str) (hcap : 2 ^ p.length ≤ q.choose k) :
    ∃ name : Str, name.length = q ∧ name.count true = k ∧
      decodeFixedName p.length name = some p := by
  obtain ⟨hl, hu⟩ := rankFrom_bounds p 1
  let i := decodeRank p - 2 ^ p.length
  have he : 2 ^ p.length + i = decodeRank p := by
    change 2 ^ p.length * 1 ≤ decodeRank p at hl
    dsimp only [i]
    omega
  have hi : i < 2 ^ p.length := by
    change decodeRank p < 2 ^ p.length * (1 + 1) at hu
    omega
  have hi' : i < (fixedWords q k).length := by rw [length_fixedWords]; omega
  let name := (fixedWords q k)[i]'hi'
  have hget : (fixedWords q k)[i]? = some name := List.getElem?_eq_getElem hi'
  have hm := (mem_fixedWords q k name).mp (mem_of_getOptional hget)
  refine ⟨name, hm.1, hm.2, ?_⟩
  rw [decodeFixedName_at_position hget hi, he, codeOf_decodeRank]

end ConditionalKolmogorov
