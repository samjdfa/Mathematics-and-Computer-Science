import MMS.Ordinal

namespace MMS.Paper

def NearThird (m : ℕ) (ε : ℝ) (v : Utility) : Prop :=
  ∀ g < m, |(v g : ℝ) - 1/3| < ε

private theorem total_cons (v : Utility) (x : Good) (b : Bundle) :
    total v (x::b) = v x + total v b := rfl

theorem weak_total_bounds {m : ℕ} {v : Utility} {ε : ℝ}
    (h : NearThird m ε v) (b : Bundle) (hb : ∀ g ∈ b, g < m) :
    (b.length : ℝ) * (1/3-ε) ≤ (total v b : ℝ) ∧
      (total v b : ℝ) ≤ (b.length : ℝ) * (1/3+ε) := by
  induction b with
  | nil => simp [total]
  | cons g b ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have hg := abs_lt.mp (h g (hb g (by simp)))
    rw [total_cons, Rat.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith

/-- Every triple meets the uniform approximate threshold, independently
of which original divider receives it. -/
theorem triple_approximation {m : ℕ} {v : Utility} {ε : ℝ}
    (h : NearThird m ε v) (b : Bundle) (hlen : b.length = 3)
    (hb : ∀ g ∈ b, g < m) : 1-3*ε < (total v b : ℝ) := by
  cases b with
  | nil => simp at hlen
  | cons g b =>
    have htail := (weak_total_bounds h b (fun x hx => hb x (List.mem_cons_of_mem _ hx))).1
    have hg := (abs_lt.mp (h g (hb g (by simp)))).1
    have hl : b.length = 2 := by simp only [List.length_cons] at hlen; omega
    rw [hl] at htail
    rw [total_cons, Rat.cast_add]
    push_cast at htail
    linarith

theorem small_bundle_lt_four_fifths {m : ℕ} {v : Utility} {ε : ℝ}
    (h : NearThird m ε v) (he : 0 < ε) (hsmall : ε < 1/15)
    (b : Bundle) (hlen : b.length ≤ 2) (hb : ∀ g ∈ b, g < m) :
    (total v b : ℝ) < 4/5 := by
  have ht := (weak_total_bounds h b hb).2
  have hm : (b.length : ℝ) ≤ 2 := by exact_mod_cast hlen
  have hpos : 0 ≤ 1/3+ε := by linarith
  have hle := mul_le_mul_of_nonneg_right hm hpos
  linarith

/-- With the stated epsilon bound, the value received in a triple
exceeds that of any other valid triple after removing any good. -/
theorem any_division_into_triples_efx {m : ℕ} {v : Utility} {ε : ℝ}
    (h : NearThird m ε v) (he : 0 < ε) (hsmall : ε < 1/15)
    (own other : Bundle) (ho : own.length = 3) (ht : other.length = 3)
    (hown : validBundle m own = true) (hother : validBundle m other = true)
    (x : Good) (hx : x ∈ other) :
    total v (other.erase x) < total v own := by
  have hown' := triple_approximation h own ho (valid_mem hown).2
  have hlen : (other.erase x).length ≤ 2 := by rw [List.length_erase_of_mem hx, ht]
  have hother' := small_bundle_lt_four_fifths h he hsmall _ hlen (fun g hg =>
    (valid_mem hother).2 g (List.erase_subset hg))
  have hlt : (total v (other.erase x) : ℝ) < (total v own : ℝ) := by linarith
  exact_mod_cast hlt

/-- With 3n goods, every (n+1)-partition contains a bundle of size at
most two. -/
theorem more_parts_have_small_bundle (n : ℕ) (p : Allocation)
    (hp : IsPartition (n+1) (3*n) p) : ∃ b ∈ p, b.length ≤ 2 := by
  by_contra H
  have hlarge : ∀ b ∈ p, 3 ≤ b.length := by
    intro b hb
    by_contra hn
    exact H ⟨b,hb,by omega⟩
  have length_bound (parts : Allocation) :
      (∀ b ∈ parts, 3 ≤ b.length) → 3 * parts.length ≤ (flatten parts).length := by
    induction parts with
    | nil => intro _; simp [flatten]
    | cons b bs ih =>
      intro large
      have hb := large b (by simp)
      have ht := ih (fun z hz => large z (List.mem_cons_of_mem _ hz))
      simp only [flatten, List.length_cons, List.length_append]
      omega
  have hbound := length_bound p hlarge
  have hlen := hp.1
  have hgoods := hp.2.length_eq
  rw [List.length_range] at hgoods
  omega

/-- The 1-out-of-(n+1) share in the 3n-good construction is below 4/5,
whereas every valid triple has value above 4/5. -/
theorem one_more_bundle_bound {n : ℕ} {v : Utility} {ε : ℝ}
    (h : NearThird (3*n) ε v) (he : 0 < ε) (hsmall : ε < 1/15)
    (p : Allocation) (hp : IsPartition (n+1) (3*n) p) :
    (∃ b ∈ p, (total v b : ℝ) < 4/5) ∧
    (∀ b : Bundle, b.length = 3 → validBundle (3*n) b = true → 4/5 < (total v b : ℝ)) := by
  obtain ⟨b,hb,hblen⟩ := more_parts_have_small_bundle n p hp
  refine ⟨⟨b,hb,small_bundle_lt_four_fifths h he hsmall b hblen ?_⟩, ?_⟩
  · intro g hg
    apply List.mem_range.mp (hp.2.mem_iff.mp ?_)
    rw [flat_std]
    exact List.mem_flatten.mpr ⟨b,hb,hg⟩
  · intro b hlen hvalid
    have ht := triple_approximation h b hlen (valid_mem hvalid).2
    linarith

end MMS.Paper
