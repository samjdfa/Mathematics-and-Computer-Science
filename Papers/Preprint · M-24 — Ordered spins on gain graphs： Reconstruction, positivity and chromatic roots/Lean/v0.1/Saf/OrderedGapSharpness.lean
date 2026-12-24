import Saf.OrderedTwoStepGap

open scoped BigOperators

namespace Saf.OrderedWitness

inductive ThreeLevels (m : ℕ)
  | bottom : Fin m → ThreeLevels m
  | middle : ThreeLevels m
  | top : Fin m → ThreeLevels m
  deriving DecidableEq, Fintype

namespace ThreeLevels

variable {m : ℕ}

def level : ThreeLevels m → ℕ
  | .bottom _ => 0
  | .middle => 1
  | .top _ => 2

instance : Nonempty (ThreeLevels m) := ⟨.middle⟩

instance : PartialOrder (ThreeLevels m) where
  le x y := x=y ∨ level x<level y
  le_refl x := Or.inl rfl
  le_trans x y z h₁ h₂ := by
    rcases h₁ with rfl|h₁ <;> rcases h₂ with rfl|h₂
    · exact Or.inl rfl
    · exact Or.inr h₂
    · exact Or.inr h₁
    · exact Or.inr (h₁.trans h₂)
  le_antisymm x y h₁ h₂ := by
    rcases h₁ with h₁|h₁
    · exact h₁
    rcases h₂ with h₂|h₂
    · exact h₂.symm
    · omega

instance : DecidableLE (ThreeLevels m) := fun x y => show Decidable (x=y ∨ level x<level y) from inferInstance

def bottoms (m : ℕ) : Finset (ThreeLevels m) :=
  Finset.univ.map ⟨.bottom,ThreeLevels.bottom.inj⟩

def tops (m : ℕ) : Finset (ThreeLevels m) :=
  Finset.univ.map ⟨.top,ThreeLevels.top.inj⟩

theorem below_bottom (i : Fin m) : below (.bottom i : ThreeLevels m)={.bottom i} := by
  classical
  ext x
  cases x <;> simp [below,LE.le,level]

theorem below_middle (m : ℕ) : below (.middle : ThreeLevels m)=insert .middle (bottoms m) := by
  classical
  ext x
  cases x <;> simp [below,bottoms,Finset.mem_map,LE.le,level]

theorem below_top (i : Fin m) :
    below (.top i : ThreeLevels m)=insert (.top i) (insert .middle (bottoms m)) := by
  classical
  ext x
  cases x <;> simp [below,bottoms,Finset.mem_map,LE.le,level]

theorem above_top (i : Fin m) : above (.top i : ThreeLevels m)={.top i} := by
  classical
  ext x
  cases x <;> simp [above,LE.le,level]

theorem above_middle (m : ℕ) : above (.middle : ThreeLevels m)=insert .middle (tops m) := by
  classical
  ext x
  cases x <;> simp [above,tops,Finset.mem_map,LE.le,level]

theorem above_bottom (i : Fin m) :
    above (.bottom i : ThreeLevels m)=insert (.bottom i) (insert .middle (tops m)) := by
  classical
  ext x
  cases x <;> simp [above,tops,Finset.mem_map,LE.le,level]

theorem incoming_values (i : Fin m) :
    incoming (.bottom i : ThreeLevels m)=1 ∧ incoming (.middle : ThreeLevels m)=2*m+1 ∧
    incoming (.top i : ThreeLevels m)=3*m+3 := by
  classical
  have hm : (.middle : ThreeLevels m)∉bottoms m := by simp [bottoms,Finset.mem_map]
  have ht : (.top i : ThreeLevels m)∉insert .middle (bottoms m) := by simp [bottoms,Finset.mem_map]
  have hl (j : Fin m) : lowerSize (.bottom j : ThreeLevels m)=1 := by simp [lowerSize,below_bottom]
  have hCard : (bottoms m).card=m := by simp [bottoms]
  have hSum : (∑ x∈bottoms m, lowerSize x)=(m:ℝ) := by simp [bottoms,hl]
  have hlm : lowerSize (.middle : ThreeLevels m)=m+1 := by
    simp [lowerSize,below_middle,Finset.card_insert_of_notMem hm,hCard]
  have hlt : lowerSize (.top i : ThreeLevels m)=m+2 := by
    rw [lowerSize,below_top,Finset.card_insert_of_notMem ht,Finset.card_insert_of_notMem hm,hCard]
    push_cast
    ring
  refine ⟨by simp [incoming,below_bottom,hl],?_,?_⟩
  · rw [incoming,below_middle,Finset.sum_insert hm,hlm,hSum]
    ring
  · rw [incoming,below_top,Finset.sum_insert ht,Finset.sum_insert hm,hlt,hlm,hSum]
    ring

theorem outgoing_values (i : Fin m) :
    outgoing (.top i : ThreeLevels m)=1 ∧ outgoing (.middle : ThreeLevels m)=2*m+1 ∧
    outgoing (.bottom i : ThreeLevels m)=3*m+3 := by
  classical
  have hm : (.middle : ThreeLevels m)∉tops m := by simp [tops,Finset.mem_map]
  have hb : (.bottom i : ThreeLevels m)∉insert .middle (tops m) := by simp [tops,Finset.mem_map]
  have hu (j : Fin m) : upperSize (.top j : ThreeLevels m)=1 := by simp [upperSize,above_top]
  have hCard : (tops m).card=m := by simp [tops]
  have hSum : (∑ x∈tops m, upperSize x)=(m:ℝ) := by simp [tops,hu]
  have hum : upperSize (.middle : ThreeLevels m)=m+1 := by
    simp [upperSize,above_middle,Finset.card_insert_of_notMem hm,hCard]
  have hub : upperSize (.bottom i : ThreeLevels m)=m+2 := by
    rw [upperSize,above_bottom,Finset.card_insert_of_notMem hb,Finset.card_insert_of_notMem hm,hCard]
    push_cast
    ring
  refine ⟨by simp [outgoing,above_top,hu],?_,?_⟩
  · rw [outgoing,above_middle,Finset.sum_insert hm,hum,hSum]
    ring
  · rw [outgoing,above_bottom,Finset.sum_insert hb,Finset.sum_insert hm,hub,hum,hSum]
    ring

theorem maxima (i : Fin m) :
    incomingMax (Q := ThreeLevels m)=3*m+3 ∧ outgoingMax (Q := ThreeLevels m)=3*m+3 := by
  obtain ⟨x,hx⟩ := maxValue_attained (incoming (Q := ThreeLevels m))
  obtain ⟨y,hy⟩ := maxValue_attained (outgoing (Q := ThreeLevels m))
  have hp := (incoming_values i).2.2 ▸ value_le_max incoming (.top i)
  have hq := (outgoing_values i).2.2 ▸ value_le_max outgoing (.bottom i)
  refine ⟨le_antisymm ?_ hp,le_antisymm ?_ hq⟩
  · change incoming x=incomingMax (Q := ThreeLevels m) at hx
    rw [← hx]
    cases x with
    | bottom j => rw [(incoming_values j).1]; positivity
    | middle => rw [(incoming_values i).2.1]; linarith
    | top j => rw [(incoming_values j).2.2]
  · change outgoing y=outgoingMax (Q := ThreeLevels m) at hy
    rw [← hy]
    cases y with
    | top j => rw [(outgoing_values j).1]; positivity
    | middle => rw [(outgoing_values i).2.1]; linarith
    | bottom j => rw [(outgoing_values j).2.2]

theorem middle_ratio (i : Fin m) :
    incoming (.middle : ThreeLevels m)*outgoing (.middle : ThreeLevels m)/
      (incomingMax (Q := ThreeLevels m)*outgoingMax (Q := ThreeLevels m)) =
      ((2*(m:ℝ)+1)/(3*(m:ℝ)+3))^2 := by
  rw [(incoming_values i).2.1,(outgoing_values i).2.1,(maxima i).1,(maxima i).2]
  ring

end ThreeLevels

/-- Every smaller candidate constant fails on the actual
three-level ordered target of the manuscript. -/
theorem ordered_two_step_gap_sharp (c : ℝ) (hc : c<4/9) :
    ∃ m : ℕ, 0<m ∧ (∃ x y : ThreeLevels m, x<y) ∧
      c*(incomingMax (Q := ThreeLevels m)*outgoingMax (Q := ThreeLevels m)) <
        incoming (.middle : ThreeLevels m)*outgoing (.middle : ThreeLevels m) := by
  let δ := (4/9:ℝ)-c
  have hδ : 0<δ := by dsimp [δ]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (4/(9*δ))
  let m := n+1
  let i : Fin m := ⟨0,by dsimp [m]; omega⟩
  have hm : 0<m := i.isLt
  have hK : (0:ℝ)<(m:ℝ)+1 := by positivity
  have hLarge : 4/(9*δ)<(m:ℝ)+1 := hn.trans_le (by dsimp [m]; push_cast; linarith)
  have hSmall : 4/(9*((m:ℝ)+1))<δ := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have ht := (div_lt_iff₀ (by positivity : 0<9*δ)).mp hLarge
    linarith only [ht,mul_comm ((m:ℝ)+1) (9*δ)]
  have hErr :
      (4/9:ℝ)-((2*(m:ℝ)+1)/(3*(m:ℝ)+3))^2=
        (4*(m:ℝ)+3)/(9*((m:ℝ)+1)^2) := by
    field_simp
    ring
  have hLess : (4*(m:ℝ)+3)/(9*((m:ℝ)+1)^2)≤4/(9*((m:ℝ)+1)) := by
    have he : 4/(9*((m:ℝ)+1))=(4*((m:ℝ)+1))/(9*((m:ℝ)+1)^2) := by field_simp; ring
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hRatio : c<((2*(m:ℝ)+1)/(3*(m:ℝ)+3))^2 := by dsimp [δ] at hSmall; linarith
  refine ⟨m,hm,⟨.bottom i,.middle,?_⟩,?_⟩
  · exact lt_of_le_of_ne (Or.inr (by decide)) (by intro h; cases h)
  · rw [← ThreeLevels.middle_ratio i] at hRatio
    exact (lt_div_iff₀ (by rw [(ThreeLevels.maxima i).1,(ThreeLevels.maxima i).2]; positivity)).mp hRatio

end Saf.OrderedWitness
