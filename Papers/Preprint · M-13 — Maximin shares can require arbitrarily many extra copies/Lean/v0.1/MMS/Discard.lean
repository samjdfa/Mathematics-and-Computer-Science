import MMS.Growth
import Mathlib.Data.List.Perm.Basic

/-!
# Retaining disjoint triples
A bundle of length l and label sum a pays 20(l-3)+a-19.
A four-good bundle pays at least one, even when a=0.
This combines the first two discards of Lemma 3 into a single induction.
-/
namespace MMS
open List
set_option autoImplicit false

def extra (m : ℕ) (xs : Bundle) :=
  ((List.range m).map fun g => xs.count g - 1).sum

theorem cost_eq (m : ℕ) (a : Allocation) :
    copyCost m a = extra m (flatten a) := by
  simp only [copyCost, extra, List.count, countP_eq_length_filter]

theorem extra_mono (m : ℕ) {a b : Bundle} (h : a <+ b) :
    extra m a ≤ extra m b :=
  List.sum_le_sum (fun g _ => Nat.sub_le_sub_right (h.count_le g) _)

theorem extra_cons (m g : ℕ) (b : Bundle) (hg : g < m) :
    extra m (g :: b) = extra m b + if g ∈ b then 1 else 0 := by
  classical
  have aux : ∀ l : Bundle, l.Nodup →
      (l.map (fun x => count x (g::b) - 1)).sum =
      (l.map (fun x => b.count x - 1)).sum + if g ∈ l ∧ g ∈ b then 1 else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro hn
      obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      rw [ih hn, List.count_cons]
      by_cases he : g = x
      · subst x
        by_cases h : g ∈ b
        · have hp := List.count_pos_iff.mpr h
          simp [hx,h]
          omega
        · simp [hx,h,List.count_eq_zero.mpr h]
      · simp [he, Nat.add_assoc]
  simpa only [List.mem_range, hg, true_and] using aux (List.range m) List.nodup_range

theorem extra_nil (m : ℕ) : extra m [] = 0 := by
  simp [extra]

theorem valid_mem {m : ℕ} {b : Bundle} (h : validBundle m b = true) :
    b.Nodup ∧ ∀ x ∈ b, x < m := by
  induction b with
  | nil => simp
  | cons g b ih =>
    simp [validBundle] at h
    have hrest := ih h.2
    simp [h.1.1, h.1.2, hrest.1]
    exact hrest.2

theorem flat_valid {m : ℕ} {a : Allocation} (h : validAllocation m a = true) :
    ∀ x ∈ flatten a, x < m := by
  induction a with
  | nil => simp [flatten]
  | cons b bs ih =>
    have hh : validBundle m b = true ∧ validAllocation m bs = true := by
      simpa [validAllocation] using h
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact (valid_mem hh.1).2 x hx
    · exact ih hh.2 x hx

theorem flat_std (a : Allocation) : flatten a = List.flatten a := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [flatten, ih]

theorem flat_app (a b : Allocation) : flatten (a++b) = flatten a ++ flatten b := by
  simp only [flat_std, List.flatten_append]

theorem flat_sub {a b : Allocation} (h : a <+ b) : flatten a <+ flatten b := by
  rw [flat_std,flat_std]
  exact h.flatten

theorem worth_sub (v : Valuation) {xs ys : Bundle}
    (hp : ∀ x ∈ ys, 0 ≤ v x) (h : xs <+ ys) : worth v xs ≤ worth v ys := by
  induction h with
  | slnil => exact le_rfl
  | @cons xs ys x _ ih =>
    have hx := hp x (by simp)
    have ht := ih (fun g hg => hp g (by simp [hg]))
    rw [worth]
    omega
  | @cons₂ xs ys x _ ih =>
    have ht := ih (fun g hg => hp g (by simp [hg]))
    simp only [worth]
    omega

theorem worth_nodup (v : Valuation) (m : ℕ) (xs : Bundle)
    (hp : ∀ x < m, 0 ≤ v x) (h : xs.Nodup) (hm : ∀ x ∈ xs, x < m) :
    worth v xs ≤ worth v (List.range m) := by
  obtain ⟨l,hperm,hsub⟩ := List.subperm_iff.mp
    (List.subperm_of_subset h (show xs ⊆ List.range m from
      fun _ hx => List.mem_range.mpr (hm _ hx)))
  rw [← worth_perm v hperm]
  exact worth_sub v (fun x hx => hp x (List.mem_range.mp (hperm.mem_iff.mp hx))) hsub

-- Split an occurrence list into a duplicate-free sublist and the cost
-- of the discarded copies. Length and total label are bounded together.
theorem occurrence_bound (v : Valuation) (m : ℕ) (xs : Bundle)
    (hv : ∀ x < m, 0 ≤ v x ∧ v x ≤ 16)
    (hm : ∀ x ∈ xs, x < m) :
    xs.length ≤ m + extra m xs ∧
    worth v xs ≤ worth v (List.range m) + 16*(extra m xs : ℤ) := by
  have aux : ∃ ys : Bundle, ys <+ xs ∧ ys.Nodup ∧
      xs.length ≤ ys.length + extra m xs ∧
      worth v xs ≤ worth v ys + 16*(extra m xs : ℤ) := by
    induction xs with
    | nil => exact ⟨[], by simp [extra_nil]⟩
    | cons x xs ih =>
      obtain ⟨ys,hs,hn,hl,hw⟩ := ih (fun y hy => hm y (by simp [hy]))
      have hx := hm x (by simp)
      have hvx := (hv x hx).2
      rw [extra_cons _ _ _ hx]
      by_cases he : x ∈ xs
      · refine ⟨ys,hs.cons x,hn,?_⟩
        simp only [if_pos he, length_cons, worth]
        omega
      · refine ⟨x::ys,hs.cons₂ x,List.nodup_cons.mpr
          ⟨fun hx => he (hs.subset hx),hn⟩,?_⟩
        simp only [if_neg he, length_cons, worth]
        omega
  obtain ⟨ys,hs,hn,hl,hw⟩ := aux
  have hmy : ∀ y ∈ ys, y < m := fun y hy => hm y (hs.subset hy)
  have hsiz := (List.subperm_of_subset hn (show ys ⊆ List.range m from
    fun _ hy => List.mem_range.mpr (hmy _ hy))).length_le
  rw [length_range] at hsiz
  have hvy := worth_nodup v m ys (fun x hx => (hv x hx).1) hn hmy
  omega

theorem overlap_cost (m : ℕ) (a b : Bundle)
    (h : ¬ List.Disjoint a b) (hm : ∀ x ∈ a, x < m) :
    extra m b + 1 ≤ extra m (a++b) := by
  induction a with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.cons_append, extra_cons _ _ _ (hm x (by simp))]
    by_cases hx : x ∈ b
    · have hsub : b <+ (xs++b) := List.sublist_append_right _ _
      have hmono := extra_mono m hsub
      rw [if_pos (List.mem_append.mpr (Or.inr hx))]
      omega
    · have htail : ¬ List.Disjoint xs b := by
        intro hd
        apply h
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        · exact hd hy
      have hle := ih htail (fun y hy => hm y (by simp [hy]))
      omega

def Proper (v : Valuation) (b : Bundle) := b.length = 3 ∧ worth v b = 19

def Shape (v : Valuation) (b : Bundle) :=
  3 ≤ b.length ∧ 0 ≤ worth v b ∧ (b.length = 3 → 19 ≤ worth v b)

theorem retain_raw (v : Valuation) (m : ℕ) (a : Allocation)
    (hvalid : validAllocation m a = true)
    (hshape : ∀ b ∈ a, Shape v b) :
    ∃ r : Allocation, r <+ a ∧ (flatten r).Nodup ∧ (∀ b ∈ r, Proper v b) ∧
      (a.length : ℤ) - r.length ≤ (extra m (flatten a) : ℤ) +
        20*((flatten a).length : ℤ) - 79*(a.length : ℤ) + worth v (flatten a) := by
  induction a with
  | nil => exact ⟨[], by simp [flatten,extra_nil,worth]⟩
  | cons b bs ih =>
    have hv : validBundle m b = true ∧ validAllocation m bs = true := by
      simpa [validAllocation] using hvalid
    obtain ⟨r,hr,hn,hp,hl⟩ := ih hv.2 (fun c hc => hshape c (by simp [hc]))
    obtain ⟨hb,hv0,hv19⟩ := hshape b (by simp)
    have hm := extra_mono m (show flatten bs <+ (b ++ flatten bs) from
      List.sublist_append_right _ _)
    have hgood := valid_mem hv.1
    rw [flatten, List.length_append, worth_append, List.length_cons]
    by_cases hd : List.Disjoint b (flatten bs)
    · by_cases he : Proper v b
      · have hd' : List.Disjoint b (flatten r) :=
          fun _ hx hy => hd hx ((flat_sub hr).subset hy)
        refine ⟨b::r, hr.cons₂ b, List.nodup_append.mpr ⟨hgood.1,hn,hd'⟩,?_,?_⟩
        · simp only [List.forall_mem_cons]
          exact ⟨he,hp⟩
        · obtain ⟨hb',hv'⟩ := he
          rw [List.length_cons]
          omega
      · refine ⟨r, hr.cons b,hn,hp,?_⟩
        unfold Proper at he
        omega
    · have hover := overlap_cost m _ _ hd hgood.2
      exact ⟨r, hr.cons b,hn,hp,by omega⟩

/-- Lemma 3. All structural prerequisites are explicit, and no retention
or counting conclusion is assumed. The sublist records original recipients. -/
theorem retain (v : Valuation) (n : ℕ) (a : Allocation) (hlen : a.length = n)
    (hvalid : validAllocation (3*n) a = true)
    (hv : ∀ x < 3*n, 0 ≤ v x ∧ v x ≤ 16)
    (hsum : worth v (List.range (3*n)) = 19*(n : ℤ))
    (hshape : ∀ b ∈ a, Shape v b) :
    ∃ r : Allocation, r <+ a ∧ (flatten r).Nodup ∧ (∀ b ∈ r, Proper v b) ∧
      n ≤ r.length + 37*copyCost (3*n) a := by
  obtain ⟨r,hr,hn,hp,hl⟩ := retain_raw v _ a hvalid hshape
  obtain ⟨hlength,hweight⟩ := occurrence_bound v _ _ hv (flat_valid hvalid)
  refine ⟨r,hr,hn,hp,?_⟩
  rw [cost_eq]
  omega

end MMS
