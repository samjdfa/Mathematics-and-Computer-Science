import P2_GroupLabelProximity.Proofs.LabelClasses

namespace BasisExchange.P2

open Finset

variable {E ι : Type} [DecidableEq E] {G : ι → Type} [∀ i, AddCommGroup (G i)]

/-- Double counting the exchange edges incident to the high vertices.
The degree inequalities have been cleared of denominators. -/
theorem high_column {A U : Finset E} {m : ℕ} (edge : E → E → Prop)
    [DecidableRel edge] (positive : 0 < A.card)
    (many : A.card < 2 * U.card)
    (high : ∀ b ∈ U, A.card < (2 * m) * (A.filter (edge b)).card) :
    ∃ a ∈ A, A.card < (4 * m) * (U.filter fun b => edge b a).card := by
  classical
  let row := fun b => (A.filter (edge b)).card
  let col := fun a => (U.filter fun b => edge b a).card
  have double : (∑ b ∈ U, row b) = ∑ a ∈ A, col a := by
    simp only [row, col, card_filter]
    exact sum_comm
  have rows : U.card * A.card ≤ (2 * m) * ∑ b ∈ U, row b := by
    calc
      _ = ∑ _b ∈ U, A.card := by simp [Nat.mul_comm]
      _ ≤ ∑ b ∈ U, (2 * m) * row b := sum_le_sum fun b hb => (high b hb).le
      _ = _ := by rw [mul_sum]
  by_contra! none
  have cols : (4 * m) * (∑ a ∈ A, col a) ≤ A.card * A.card := by
    calc
      _ = ∑ a ∈ A, (4 * m) * col a := by rw [mul_sum]
      _ ≤ ∑ _a ∈ A, A.card := sum_le_sum fun a ha => none a ha
      _ = _ := by simp
  have strict := Nat.mul_lt_mul_of_pos_right many positive
  have rows₂ := Nat.mul_le_mul_left 2 rows
  have left : A.card * A.card < (4 * m) * (∑ b ∈ U, row b) := by
    calc
      _ < (2 * U.card) * A.card := strict
      _ = 2 * (U.card * A.card) := by ac_rfl
      _ ≤ 2 * ((2 * m) * ∑ b ∈ U, row b) := rows₂
      _ = _ := by rw [show 4 = 2 * 2 from rfl]; ac_rfl
  rw [double] at left
  exact (not_lt_of_ge cols) left

/-- If every admissible witness failed a coordinate, the candidate set
would lie in the union of one class for each witness-coordinate pair.
This counts the excluded fibers without choosing a particular fiber first. -/
theorem escapes_label_classes {D P Q : Finset E} {R : Finset ι} {H n : ℕ}
    (ψ : E → (i : ι) → G i) (bad : E → (i : ι) → G i) (valid : E → E → Prop)
    (domain : P ⊆ D)
    (witness : ∀ e ∈ P, ∃ q ∈ Q, valid e q)
    (small : ∀ i ∈ R, ∀ v : G i, H * (labelClass D (fun e => ψ e i) v).card ≤ n)
    (more : Q.card * R.card * n < H * P.card) :
    ∃ e ∈ P, ∃ q ∈ Q, valid e q ∧ ∀ i ∈ R, ψ e i ≠ bad q i := by
  classical
  let U := (Q ×ˢ R).biUnion fun qi => labelClass D (fun e => ψ e qi.2) (bad qi.1 qi.2)
  by_contra! none
  have sub : P ⊆ U := by
    intro e he
    obtain ⟨q, hq, works⟩ := witness e he
    obtain ⟨i, hi, eq⟩ := none e he q hq works
    apply mem_biUnion.mpr
    refine ⟨(q, i), mem_product.mpr ⟨hq, hi⟩, ?_⟩
    exact mem_filter.mpr ⟨domain he, eq⟩
  have upper : U.card ≤
      ∑ qi ∈ Q ×ˢ R, (labelClass D (fun e => ψ e qi.2) (bad qi.1 qi.2)).card := by
    first | exact card_biUnion_le | exact card_biUnion_le _ _
  have hcard : H * P.card ≤ Q.card * R.card * n := by
    calc
      _ ≤ H * U.card := Nat.mul_le_mul_left H (card_le_card sub)
      _ ≤ H * ∑ qi ∈ Q ×ˢ R, (labelClass D (fun e => ψ e qi.2) (bad qi.1 qi.2)).card :=
        Nat.mul_le_mul_left H upper
      _ = ∑ qi ∈ Q ×ˢ R, H * (labelClass D (fun e => ψ e qi.2) (bad qi.1 qi.2)).card :=
        mul_sum
      _ ≤ ∑ _qi ∈ Q ×ˢ R, n :=
        sum_le_sum fun qi hi => small qi.2 (mem_product.mp hi).2 _
      _ = _ := by simp [card_product, Nat.mul_comm, Nat.mul_left_comm]
  exact (not_lt_of_ge hcard) more

/-- Arithmetic budget for the first and second dense choices. -/
theorem dense_budget {m k r d n t : ℕ} (hr : 0 < r) (hk : 0 < k) (ht : t ≤ k)
    (half : 2 * r ≤ m) (many : n < (4 * m) * d) :
    r * t * n < (2 * k * m ^ 2) * d := by
  have mult : 0 < r * k := Nat.mul_pos hr hk
  have hleft := Nat.mul_lt_mul_of_pos_left many mult
  have coeff : (r * k) * (4 * m) ≤ 2 * k * m ^ 2 := by
    calc
      _ = (2 * r) * (2 * k * m) := by
        rw [show 4 = 2 * 2 from rfl]
        ac_rfl
      _ ≤ m * (2 * k * m) := Nat.mul_le_mul_right _ half
      _ = _ := by rw [pow_two]; ac_rfl
  calc
    _ ≤ r * k * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left r ht)
    _ < (r * k) * ((4 * m) * d) := hleft
    _ = ((r * k) * (4 * m)) * d := by rw [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right d coeff

end BasisExchange.P2
