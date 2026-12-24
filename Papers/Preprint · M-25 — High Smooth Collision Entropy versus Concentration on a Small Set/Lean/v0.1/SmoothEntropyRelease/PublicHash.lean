import SmoothEntropyRelease.Toeplitz
import SmoothEntropyRelease.EntropyComparison

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators

noncomputable section

variable {X Y H : Type*} [Fintype X] [Fintype Y] [Fintype H]
  [DecidableEq X] [DecidableEq Y] [DecidableEq H]

def pushLaw (map : X → Y) (p : X → ℝ) (y : Y) : ℝ :=
  ∑ x, if map x = y then p x else 0

def publicLaw (hash : H → X → Y) (p : X → ℝ) (z : H × Y) : ℝ :=
  pushLaw (hash z.1) p z.2 / (Fintype.card H : ℝ)

theorem pushLaw_probability (map : X → Y) {p : X → ℝ} (hp : probability p) :
    probability (pushLaw map p) := by
  refine ⟨fun y => sum_nonneg fun x _ => ?_, ?_⟩
  · split
    · exact hp.1 x
    · exact le_rfl
  · unfold pushLaw
    rw [sum_comm]
    simpa using hp.2

/-- The collision sum of a pushforward is the probability that two
independent inputs fall in the same fiber. -/
theorem collision_pushLaw (map : X → Y) (p : X → ℝ) :
    collisionMass (pushLaw map p) =
      ∑ x, ∑ x', if map x = map x' then p x * p x' else 0 := by
  have point (y : Y) : pushLaw map p y ^ 2 =
      ∑ x, (if map x = y then p x else 0) * pushLaw map p y := by
    rw [← sum_mul]
    exact pow_two _
  unfold collisionMass
  simp_rw [point]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (map x) (mem_univ _)]
  · simp only [if_pos rfl, pushLaw, mul_sum]
    apply sum_congr rfl
    intro x' _
    by_cases he : map x = map x'
    · simp [he]
    · simp [he, Ne.symm he]
  · intro y _ hy
    simp [Ne.symm hy]

theorem publicLaw_probability [Nonempty H] (hash : H → X → Y) {p : X → ℝ} (hp : probability p) :
    probability (publicLaw hash p) := by
  refine ⟨fun z => div_nonneg ((pushLaw_probability _ hp).1 _) (by positivity), ?_⟩
  unfold publicLaw
  rw [Fintype.sum_prod_type]
  simp_rw [← sum_div, (pushLaw_probability _ hp).2]
  simp [show (Fintype.card H : ℝ) ≠ 0 by positivity]

/-- The public-seed collision identity. The off-diagonal hypothesis
is the exact uniform-fiber consequence of the Toeplitz map. -/
theorem public_collision_identity [Nonempty H] [Nonempty Y]
    (hash : H → X → Y) {p : X → ℝ} (hp : probability p)
    (off : ∀ x x', x ≠ x' →
      (∑ h : H, if hash h x = hash h x' then (1 : ℝ) else 0) =
        (Fintype.card H : ℝ) / (Fintype.card Y : ℝ)) :
    (Fintype.card (H × Y) : ℝ) * collisionMass (publicLaw hash p) =
      1 + ((Fintype.card Y : ℝ) - 1) * collisionMass p := by
  let M : ℝ := Fintype.card H
  let D : ℝ := Fintype.card Y
  have hM : M ≠ 0 := by dsimp [M]; positivity
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have kernel (x x' : X) :
      (∑ h : H, if hash h x = hash h x' then p x * p x' else 0) =
        M / D * (p x * p x') +
          (if x = x' then (M - M / D) * p x ^ 2 else 0) := by
    by_cases he : x = x'
    · subst x'
      simp only [if_pos rfl, sum_const, card_univ, nsmul_eq_mul, M]
      ring
    · have hf (h : H) :
          (if hash h x = hash h x' then p x * p x' else 0) =
            (if hash h x = hash h x' then (1 : ℝ) else 0) * (p x * p x') := by
        split <;> simp
      simp_rw [hf, ← sum_mul, off x x' he, if_neg he, add_zero]
  have sumHashes :
      (∑ h : H, collisionMass (pushLaw (hash h) p)) =
        M / D + (M - M / D) * collisionMass p := by
    simp_rw [collision_pushLaw]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset H)), kernel, sum_add_distrib]
    have first (x : X) : (∑ x', M / D * (p x * p x')) = M / D * p x := by
      simp only [← mul_assoc, ← mul_sum, hp.2, mul_one]
    simp_rw [first]
    rw [← mul_sum, hp.2, mul_one]
    congr 1
    unfold collisionMass
    simp [← mul_sum]
  have publicSum : collisionMass (publicLaw hash p) =
      (∑ h : H, collisionMass (pushLaw (hash h) p)) / M ^ 2 := by
    unfold collisionMass publicLaw M
    rw [Fintype.sum_prod_type]
    simp only [div_pow, ← sum_div]
  rw [publicSum, sumHashes, Fintype.card_prod, Nat.cast_mul]
  change M * D * ((M / D + (M - M / D) * collisionMass p) / M ^ 2) = _
  field_simp [hM, hD] <;> ring

/-- A small input set gives an output event whose cardinality is at
most the number of seeds times the input-set cardinality. -/
def publicImage (hash : H → X → Y) (A : Finset X) : Finset (H × Y) :=
  univ.filter fun z => z.2 ∈ A.image (hash z.1)

theorem publicImage_card (hash : H → X → Y) (A : Finset X) :
    (publicImage hash A).card ≤ Fintype.card H * A.card := by
  let e : (Σ _h : H, Y) ↪ H × Y :=
    ⟨fun z => (z.1, z.2), by
      rintro ⟨h, y⟩ ⟨h', y'⟩ he
      have hh : h = h' := congrArg Prod.fst he
      subst h'
      have hy : y = y' := congrArg Prod.snd he
      subst y'
      rfl⟩
  have he : publicImage hash A =
      ((univ : Finset H).sigma (fun h => A.image (hash h))).map e := by
    ext z
    rcases z with ⟨h, y⟩
    constructor
    · intro hz
      exact mem_map.mpr ⟨⟨h, y⟩, mem_sigma.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩, rfl⟩
    · intro hz
      obtain ⟨⟨h', y'⟩, hz, he⟩ := mem_map.mp hz
      change (h', y') = (h, y) at he
      cases he
      exact mem_filter.mpr ⟨mem_univ _, (mem_sigma.mp hz).2⟩
  rw [he, card_map, card_sigma]
  calc
    _ ≤ ∑ _h : H, A.card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp

theorem publicImage_mass [Nonempty H] (hash : H → X → Y) {p : X → ℝ}
    (hp : probability p) (A : Finset X) :
    groupMass A p ≤ groupMass (publicImage hash A) (publicLaw hash p) := by
  have hH : 0 < (Fintype.card H : ℝ) := by positivity
  have input (h : H) : groupMass A p ≤ groupMass (A.image (hash h)) (pushLaw (hash h) p) := by
    unfold groupMass pushLaw
    rw [sum_comm]
    calc
      (∑ x ∈ A, p x) = ∑ x ∈ A, ∑ y ∈ A.image (hash h),
          if hash h x = y then p x else 0 := by
        apply sum_congr rfl
        intro x hx
        symm
        rw [sum_eq_single_of_mem (hash h x) (mem_image_of_mem _ hx)]
        · simp
        · intro y _ hne
          simp [Ne.symm hne]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        sum_nonneg fun y _ => by split <;> simp [hp.1 x]
  unfold groupMass publicImage
  rw [sum_filter, Fintype.sum_prod_type]
  have point (h : H) :
      (∑ y : Y, if y ∈ A.image (hash h) then publicLaw hash p (h, y) else 0) =
        groupMass (A.image (hash h)) (pushLaw (hash h) p) / (Fintype.card H : ℝ) := by
    simp only [← sum_filter, filter_mem_eq_inter, univ_inter, publicLaw, groupMass, sum_div]
  simp_rw [point]
  calc
    _ = ∑ _h : H, groupMass A p / (Fintype.card H : ℝ) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      field_simp [hH.ne']
    _ ≤ _ := sum_le_sum fun h _ => div_le_div_of_nonneg_right (input h) hH.le

end
end SmoothEntropyRelease
