/-
Counting (M-03): few strings have a short description.

"Fewer than `2^m` strings have a program shorter than `m`": there are only
`2^m − 1` such programs.  Consequences: the counting lower bound of Theorem
`thm:cardinality`, and Proposition `prop:tail` — among the `2^M` targets of
length `M`, at most `2 · 2^{M−q}` have complexity at most `M − q` given a view.

STATUS: UNCHECKED — this file has not been compiled (the session has no shell).
-/
import Mathlib
import ConditionalKolmogorov.Model

namespace ConditionalKolmogorov

open scoped Classical

/-! ### Binary strings of a given length -/

/-- The binary strings of length `n`. -/
def exact : ℕ → Finset Str
  | 0 => {[]}
  | n + 1 => (exact n).image (fun p => false :: p) ∪ (exact n).image (fun p => true :: p)

lemma mem_exact (n : ℕ) (p : Str) : p ∈ exact n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [exact]
  | succ n ih =>
      simp only [exact, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;> rw [ih] at hq <;> simp [hq]
      · intro h
        cases p with
        | nil => simp at h
        | cons a p' =>
            cases a
            · exact Or.inl ⟨p', (ih _).mp (by simpa using h), rfl⟩
            · exact Or.inr ⟨p', (ih _).mp (by simpa using h), rfl⟩

lemma card_exact (n : ℕ) : (exact n).card = 2 ^ n := by
  induction n with
  | zero => simp [exact]
  | succ n ih =>
      have hinj (a : Bool) : Function.Injective (fun p : Str => a :: p) :=
        fun x y h => by cases h; rfl
      have hdisj : Disjoint ((exact n).image (fun p => false :: p))
          ((exact n).image (fun p => true :: p)) := by
        rw [Finset.disjoint_left]
        intro p hp q hq hpq
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hq
        rw [hpq] at hb
        simp at hb
      simp only [exact]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (hinj false),
        Finset.card_image_of_injective _ (hinj true), ih, pow_succ]
      ring

/-- The binary strings shorter than `m`. -/
def shortOf (m : ℕ) : Finset Str := (Finset.range m).biUnion exact

lemma mem_shortOf (m : ℕ) (p : Str) : p ∈ shortOf m ↔ p.length < m := by
  unfold shortOf
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hmem⟩
    rw [mem_exact] at hmem
    rw [hmem]
    exact Finset.mem_range.mp hk
  · intro h
    exact ⟨p.length, Finset.mem_range.mpr h, (mem_exact _ _).mpr rfl⟩

lemma shortOf_succ (m : ℕ) : shortOf (m + 1) = exact m ∪ shortOf m := by
  unfold shortOf
  rw [Finset.range_succ, Finset.biUnion_insert]

/-- There are `2^m − 1` programs shorter than `m`. -/
lemma card_shortOf (m : ℕ) : (shortOf m).card < 2 ^ m := by
  induction m with
  | zero => simp [shortOf]
  | succ m ih =>
      have hdisj : Disjoint (exact m) (shortOf m) := by
        rw [Finset.disjoint_left]
        intro p hp q hq hpq
        subst hpq
        rw [mem_exact] at hp
        rw [mem_shortOf] at hq
        omega
      rw [shortOf_succ, Finset.card_union_of_disjoint hdisj, card_exact, pow_succ]
      omega

/-! ### Few outputs have short descriptions -/

/-- The strings printed by a program shorter than `m` with auxiliary input `v`. -/
def desc (run : Str → Str → Option Str) (v : Str) (m : ℕ) : Set Str :=
  {b | ∃ p, p.length < m ∧ run p v = some b}

lemma mem_desc_iff {run : Str → Str → Option Str} {v b : Str} (hp : ∃ p, run p v = some b) :
    b ∈ desc run v m ↔ C run b v < m := by
  constructor
  · rintro ⟨p, hlen, hr⟩
    exact lt_of_le_of_lt (C_le p hr) hlen
  · intro h
    obtain ⟨p, hr, hC⟩ := exists_program hp
    exact ⟨p, by rw [← hC]; exact h, hr⟩

/-- **Counting.**  For any computer, fewer than `2^m` outputs have a program of
length below `m`. -/
theorem card_desc (run : Str → Str → Option Str) (v : Str) (m : ℕ) :
    (desc run v m).ncard < 2 ^ m := by
  have hsub : desc run v m ⊆
      (fun o => o.getD []) '' ((shortOf m).image (fun p => run p v) : Set (Option Str)) := by
    rintro b ⟨p, hlen, hr⟩
    exact ⟨some b, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨p, (mem_shortOf m p).mpr hlen, hr⟩), by simp⟩
  have h1 : (desc run v m).ncard ≤
      ((shortOf m).image (fun p => run p v) : Finset (Option Str)).card :=
    le_trans (Set.ncard_le_ncard hsub (Set.toFinite _))
      (le_trans Set.ncard_image_le (Set.ncard_coe_Finset _))
  exact lt_of_le_of_lt (h1.trans Finset.card_image_le) (card_shortOf m)

/-- Every string is printable by an optimal computer. -/
lemma printable (U : OptimalComputer) (b v : Str) : ∃ p, U.run p v = some b := by
  obtain ⟨-, hc⟩ := U.simulate (fun p _ => some p) (by computability)
  obtain ⟨p', hp', -⟩ := hc b v b rfl
  exact ⟨p', hp'⟩

/-- **Few strings have low conditional complexity. -/
theorem card_low_complexity (U : OptimalComputer) (v : Str) (m : ℕ) :
    {b : Str | C U.run b v < m}.ncard < 2 ^ m := by
  have hsub : {b : Str | C U.run b v < m} ⊆ desc U.run v m := fun b h =>
    (mem_desc_iff (printable U b v)).mp (show C U.run b v < m from h)
  exact lt_of_le_of_lt (Set.ncard_le_ncard hsub (Set.toFinite _)) (card_desc U.run v m)

/-- **Failure above the threshold** (Proposition `prop:tail`, counting form):
among the `2^M` targets of length `M`, at most `2 · 2^{M−q}` have complexity at
most `M − q` given the view `v`. -/
theorem tail_count (U : OptimalComputer) (v : Str) (M q : ℕ) :
    {B : Str | B.length = M ∧ C U.run B v ≤ M - q}.ncard ≤ 2 * 2 ^ (M - q) := by
  have hsub : {B : Str | B.length = M ∧ C U.run B v ≤ M - q} ⊆
      {b : Str | C U.run b v < M - q + 1} := by
    rintro B ⟨-, hB⟩
    exact Nat.lt_add_one_iff.mpr hB
  have h := card_low_complexity U v (M - q + 1)
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [pow_succ] at h
  omega

/-- The same bound relative to the number `2^M` of targets: a fraction of at
most `2^{1−q}`. -/
theorem tail_fraction (U : OptimalComputer) (v : Str) {M q : ℕ} (hq : q ≤ M) :
    (({B : Str | B.length = M ∧ C U.run B v ≤ M - q}).ncard : ℕ) * 2 ^ q ≤ 2 * 2 ^ M := by
  have h := tail_count U v M q
  calc ({B : Str | B.length = M ∧ C U.run B v ≤ M - q}).ncard * 2 ^ q
      ≤ (2 * 2 ^ (M - q)) * 2 ^ q := Nat.mul_le_mul (Nat.le_refl _) h
    _ = 2 * 2 ^ M := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hq]

/-- The targets of length `M` number `2^M`. -/
lemma card_targets (M : ℕ) : {B : Str | B.length = M}.ncard = 2 ^ M := by
  have h : {B : Str | B.length = M} = (exact M : Set Str) := by
    ext B
    simp [mem_exact]
  rw [h, Set.ncard_coe_Finset, card_exact]

/-- **Proposition `prop:names`, eq. `names`**, counting form.  Let `v0` be the
empty view and `v` a view whose name spells the first `b` bits of every target
of length `M`, so that a fixed rule saves `b` bits at `v` (with one constant
`c1` for all targets).  Among the `2^M` targets, at most `2 · 2^{M−u}` have
saving `C(B | v0) − C(B | v)` below `b − u − c1`. -/
theorem names_count (U : OptimalComputer) (v0 v : Str) (M b c1 u : ℕ)
    (henv : ∀ B : Str, B.length = M → C U.run B v ≤ M - b + c1) :
    {B : Str | B.length = M ∧ ((C U.run B v0 : ℤ) - (C U.run B v : ℤ)) < (b : ℤ) - (u : ℤ) - (c1 : ℤ)}.
        ncard ≤ 2 * 2 ^ (M - u) := by
  have hsub : {B : Str | B.length = M ∧
      ((C U.run B v0 : ℤ) - (C U.run B v : ℤ)) < (b : ℤ) - (u : ℤ) - (c1 : ℤ)} ⊆
      {B : Str | B.length = M ∧ C U.run B v0 ≤ M - (u + 1)} := by
    rintro B ⟨hBM, hlt⟩
    refine ⟨hBM, ?_⟩
    by_contra hcon
    have hup := henv B hBM
    omega
  have h := tail_count U v0 M (u + 1)
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hpow : 2 ^ (M - (u + 1)) ≤ 2 ^ (M - u) :=
    Nat.pow_le_pow_right _ (by omega)
  omega

/-- The relative form of `names_count`: a fraction of at most `2^{1−u}` of the
targets fail. -/
theorem names_fraction (U : OptimalComputer) (v0 v : Str) {M b c1 u : ℕ} (hu : u ≤ M)
    (henv : ∀ B : Str, B.length = M → C U.run B v ≤ M - b + c1) :
    (({B : Str | B.length = M ∧
      ((C U.run B v0 : ℤ) - (C U.run B v : ℤ)) < (b : ℤ) - (u : ℤ) - (c1 : ℤ)}.ncard : ℕ)) *
        (2 ^ u : ℕ) ≤ 2 * 2 ^ M := by
  have h := names_count U v0 v M b c1 u henv
  calc ({B : Str | B.length = M ∧
      ((C U.run B v0 : ℤ) - (C U.run B v : ℤ)) < (b : ℤ) - (u : ℤ) - (c1 : ℤ)}).ncard * 2 ^ u
      ≤ (2 * 2 ^ (M - u)) * 2 ^ u := Nat.mul_le_mul (Nat.le_refl _) h
    _ = 2 * 2 ^ M := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hu]

end ConditionalKolmogorov
