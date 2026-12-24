import MMS.FeigeGrinbergCarry

open scoped BigOperators

namespace MMS.ElevenGoods

inductive Good
  | a | b | c | d | e | f | g | h | i | j | k
  deriving DecidableEq, Fintype

open Good

def v₁ : Good → ℤ
  | a => 1 | b => 17 | c => 3 | d => 10 | e => 1 | f => 10
  | g => 7 | h => 7 | i => 7 | j => 3 | k => 18

def v₂ : Good → ℤ
  | a => 1 | b => 14 | c => 5 | d => 10 | e => 1 | f => 9
  | g => 6 | h => 7 | i => 7 | j => 5 | k => 19

def v (group : Bool) := if group then v₂ else v₁

def part₄ (group : Bool) : Fin 4 → Finset Good :=
  if group then ![{d,g,j},{a,e,k},{b,h},{c,f,i}] else ![{a,b,c},{d,e,f},{g,h,i},{j,k}]

def part₅ (group : Bool) : Fin 5 → Finset Good :=
  if group then ![{k},{b,a,e},{d,g},{f,h},{c,i,j}] else ![{b},{k},{d,c,j},{f,g},{h,i,a,e}]

private theorem unique₄ (group : Bool) (g : Good) : ∃! i, g ∈ part₄ group i := by
  cases group <;> cases g <;> decide

private theorem unique₅ (group : Bool) (g : Good) : ∃! i, g ∈ part₅ group i := by
  cases group <;> cases g <;> decide

private theorem values₄ (group : Bool) (i : Fin 4) : (∑ g ∈ part₄ group i, v group g) = 21 := by
  cases group <;> fin_cases i <;> decide

private theorem values₅ (group : Bool) (i : Fin 5) : 16 ≤ ∑ g ∈ part₅ group i, v group g := by
  cases group <;> fin_cases i <;> decide

private theorem total_value (group : Bool) : (∑ g : Good, v group g) = 84 := by
  cases group <;> decide

private theorem threshold_budget (n : ℕ) (group : Bool) (w : ℤ)
    (B : Fin n → Finset Good) (hB : ∀ g, ∃! i, g ∈ B i)
    (hv : ∀ i, w ≤ ∑ g ∈ B i, v group g) : (n : ℤ)*w ≤ 84 := by
  classical
  have htot : (∑ i : Fin n, ∑ g ∈ B i, v group g) = 84 := by
    calc
      _ = ∑ i : Fin n, ∑ g : Good, if g ∈ B i then v group g else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      _ = _ := by
        rw [Finset.sum_comm,← total_value group]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        obtain ⟨i,hi,huniq⟩ := hB g
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hj
          exact if_neg (fun h => hj (huniq j h))
        · simp
  calc
    _ = ∑ _i : Fin n, w := by simp
    _ ≤ ∑ i : Fin n, ∑ g ∈ B i, v group g := Finset.sum_le_sum (fun i _ => hv i)
    _ = 84 := htot

/-- The four- and five-bundle shares of each valuation are exactly
21 and 16, respectively. -/
theorem share_four (group : Bool) (w : ℤ) :
    (∃ B : Fin 4 → Finset Good, (∀ g, ∃! i, g ∈ B i) ∧
      ∀ i, w ≤ ∑ g ∈ B i, v group g) ↔ w ≤ 21 := by
  constructor
  · rintro ⟨B,hB,hv⟩
    have h := threshold_budget 4 group w B hB hv
    norm_num at h
    omega
  · exact fun h => ⟨part₄ group,unique₄ group,fun i => (values₄ group i).symm ▸ h⟩

theorem share_five (group : Bool) (w : ℤ) :
    (∃ B : Fin 5 → Finset Good, (∀ g, ∃! i, g ∈ B i) ∧
      ∀ i, w ≤ ∑ g ∈ B i, v group g) ↔ w ≤ 16 := by
  constructor
  · rintro ⟨B,hB,hv⟩
    have h := threshold_budget 5 group w B hB hv
    norm_num at h
    omega
  · exact fun h => ⟨part₅ group,unique₅ group,fun i => h.trans (values₅ group i)⟩

def recipientValue (a : Fin 4) := if a.val < 2 then v₁ else v₂

private theorem original_disjoint : Pairwise (fun r s => Disjoint (part₄ false r) (part₄ false s)) := by
  intro r s hrs
  exact Finset.disjoint_left.mpr (fun g hr hs => by
    obtain ⟨i,_,hi⟩ := unique₄ false g
    exact hrs ((hi r hr).trans (hi s hs).symm))

/-- Any prescribed good raises a value-20 triple for the second
group to its exact share, while the other three recipients keep
their qualifying original bundles. -/
theorem prescribed_copy (copy : Good) :
    ∃ A : Fin 4 → Finset Good, (∀ i, 21 ≤ ∑ g ∈ A i, recipientValue i g) ∧
      ∃ B : Fin 4 → Finset Good, Pairwise (fun r s => Disjoint (B r) (B s)) ∧
        copy ∉ B 2 ∧ ∀ i, A i = if i = 2 then insert copy (B i) else B i := by
  classical
  let swap : Fin 4 ≃ Fin 4 :=
    if copy ∈ part₄ false 2 then Equiv.swap 0 2 else Equiv.refl _
  let B (i : Fin 4) := part₄ false (swap i)
  have hdis : Pairwise (fun r s => Disjoint (B r) (B s)) :=
    fun _ _ he => original_disjoint (fun h => he (swap.injective h))
  have hav : copy ∉ B 2 := by
    by_cases h : copy ∈ part₄ false 2
    · change copy ∉ part₄ false (swap 2)
      simp only [swap,if_pos h,Equiv.swap_apply_right]
      exact fun he => Finset.disjoint_left.mp (original_disjoint (by decide : (0:Fin 4) ≠ 2)) he h
    · simpa [B,swap,h] using h
  have hc : 1 ≤ v₂ copy := by cases copy <;> decide
  have hB : (∑ g ∈ B 2, v₂ g) = 20 := by
    by_cases h : copy ∈ part₄ false 2
    · simp only [B,swap,if_pos h,Equiv.swap_apply_right]
      decide
    · simp only [B,swap,if_neg h,Equiv.refl_apply]
      decide
  let A (i : Fin 4) := if i = 2 then insert copy (B i) else B i
  refine ⟨A,?_,B,hdis,hav,fun _ => rfl⟩
  intro i
  fin_cases i
  · have he : recipientValue 0 = v₁ := rfl
    rw [show A 0 = B 0 from if_neg (by decide),he]
    exact (values₄ false (swap 0)).ge
  · have he : recipientValue 1 = v₁ := rfl
    rw [show A 1 = B 1 from if_neg (by decide),he]
    exact (values₄ false (swap 1)).ge
  · rw [show A 2 = insert copy (B 2) from if_pos rfl,show recipientValue 2 = v₂ from rfl,
      Finset.sum_insert hav,hB]
    omega
  · rw [show A 3 = B 3 from if_neg (by decide),show recipientValue 3 = v₂ from rfl]
    have hs : swap 3 = 3 := by
      unfold swap
      split
      · exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      · rfl
    rw [show B 3 = part₄ false (swap 3) from rfl,hs]
    decide

end MMS.ElevenGoods
