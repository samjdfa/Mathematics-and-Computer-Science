import Saf.TableRecovery

open scoped BigOperators

namespace Saf.Scalar

/-- Write a low-digit-first list in the given radix. -/
def pack (radix : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + radix * pack radix ds

def read (radix : ℕ) (index : ℕ) (n : ℕ) : ℕ :=
  match index with
  | 0 => n % radix
  | i+1 => read radix i (n / radix)

theorem div_mod_step (B d z : ℕ) (h : d < B) :
    (d+B*z)%B = d ∧ (d+B*z)/B = z := by
  have hmod : (d+B*z)%B = d := by
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_self,zero_mul,zero_mod,add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt h]
  have he := Nat.mod_add_div (d+B*z) B
  rw [hmod] at he
  exact ⟨hmod, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he)⟩

/-- The exact digits are retrieved provided no histogram entry
reaches the radix. -/
theorem read_pack (B : ℕ) (ds : List ℕ) (hB : 0 < B) (h : ∀ d ∈ ds, d < B)
    (i : ℕ) : read B i (pack B ds) = ds[i]?.getD 0 := by
  induction ds generalizing i with
  | nil =>
    induction i with
    | zero => simp [read,pack]
    | succ i ih => simpa [pack,read] using ih
  | cons d ds ih =>
    have hd := h d (by simp)
    have htail (d : ℕ) (hm : d ∈ ds) := h d (List.mem_cons_of_mem _ hm)
    obtain ⟨hmod,hdiv⟩ := div_mod_step B d (pack B ds) hd
    cases i with
    | zero => simpa only [read,pack,List.getElem?_cons_zero,Option.getD_some] using hmod
    | succ i =>
      rw [read,pack,hdiv]
      exact ih htail i

def foldDigits (R h : ℕ) (ds : List ℕ) : ℕ :=
  ∑ i ∈ (Finset.range ds.length).filter (fun i => i%R = h), ds[i]?.getD 0

theorem fold_packed (B R h : ℕ) (ds : List ℕ) (hB : 0 < B) (hd : ∀ d ∈ ds, d < B) :
    (∑ i ∈ (Finset.range ds.length).filter (fun i => i%R = h), read B i (pack B ds)) =
      foldDigits R h ds := Finset.sum_congr rfl (fun i _ => read_pack B ds hB hd i)

theorem pack_range (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B ((List.range n).map f) = ∑ i ∈ Finset.range n, f i * B^i := by
  have mk (k n : ℕ) : pack B ((List.range' k n).map f) =
      ∑ i ∈ Finset.range n, f (k+i) * B^i := by
    induction n generalizing k with
    | zero => simp [pack]
    | succ n ih =>
      rw [List.range'_succ, List.map_cons,pack,ih,Finset.sum_range_succ']
      rw [Finset.mul_sum]
      simp only [Nat.add_zero,pow_zero,mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      have he : k+1+i = k+(i+1) := by omega
      rw [he]
      ring
  simpa only [List.range_eq_range',Nat.zero_add] using mk 0 n

/-- Each natural contribution 2^w goes into the bin floor(w/B).
The coefficient bound prevents carries when reading the single integer. -/
theorem exponent_histogram {A : Type*} [DecidableEq A] (s : Finset A)
    (w : A → ℕ) (B d : ℕ) (hB : 0 < B)
    (hbound : ∀ a ∈ s, w a/B < d)
    (hcarry : s.card * 2^(B-1) < 2^B) :
    let f (i : ℕ) := ∑ a ∈ s.filter (fun a => w a/B = i), 2^(w a%B)
    (∑ a ∈ s, 2^(w a)) = pack (2^B) ((List.range d).map f) ∧
      ∀ i < d, read (2^B) i (∑ a ∈ s, 2^(w a)) = f i := by
  classical
  let f (i : ℕ) := ∑ a ∈ s.filter (fun a => w a/B = i), 2^(w a%B)
  have hf (i : ℕ) : f i < 2^B := by
    have hsub := Finset.card_le_card (Finset.filter_subset (fun a => w a/B = i) s)
    calc
      _ ≤ ∑ _ ∈ s.filter (fun a => w a/B = i), 2^(B-1) := Finset.sum_le_sum (by
        intro a _
        exact Nat.pow_le_pow_right (by decide) (by have := Nat.mod_lt (w a) hB; omega))
      _ ≤ s.card * 2^(B-1) := by simp only [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hsub
      _ < _ := hcarry
  have hpack : (∑ a ∈ s, 2^(w a)) = pack (2^B) ((List.range d).map f) := by
    rw [pack_range]
    unfold f
    simp only [Finset.sum_filter,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_eq_single (w a/B)]
    · simp only [if_pos rfl, ← pow_mul, ← pow_add]
      rw [Nat.mod_add_div]
    · intro i _ hi
      simp [hi.symm]
    · intro hn
      exact (hn (Finset.mem_range.mpr (hbound a ha))).elim
  refine ⟨hpack,?_⟩
  intro i hi
  rw [hpack,read_pack _ _ (by positivity) (fun d hd => by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    exact hf j)]
  simp [hi,List.getElem?_eq_getElem]

/-- The mixed radix code separates the number of recorded arcs
from the sum of their trial weights. -/
theorem code_quotient_remainder (R₀ R₁ m : ℕ) (u : List ℕ)
    (hm : u.length ≤ m) (h₀ : m < R₀) (h₁ : u.sum < R₁) :
    let total := (u.map (fun v => 1+R₀*v)).sum
    total < R₀*R₁ ∧ total % R₀ = u.length ∧ total / R₀ = u.sum := by
  have he : (u.map (fun v => 1+R₀*v)).sum = u.length+R₀*u.sum := by
    induction u with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      ring
  dsimp
  rw [he]
  have hd := div_mod_step R₀ u.length u.sum (hm.trans_lt h₀)
  refine ⟨?_,hd⟩
  calc
    u.length+R₀*u.sum < R₀+R₀*u.sum := Nat.add_lt_add_right (hm.trans_lt h₀) _
    _ = R₀*(u.sum+1) := by ring
    _ ≤ R₀*R₁ := Nat.mul_le_mul_left _ (by omega)

end Saf.Scalar
