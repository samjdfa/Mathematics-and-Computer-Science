import MMS.RetainedExclusions

open scoped BigOperators

namespace MMS

variable (I : Good → Item) (p : Allocation)
variable (roles : ∀ a : Fin p.length, Roles I (p.get a))
variable (group : Fin p.length → Bool)

noncomputable def chosenFirst (s : Bool) (j : ℕ) : Finset (Fin p.length) := by
  classical
  exact Finset.univ.filter (fun i => FirstPrefix s j (I (roles i).high))

noncomputable def chosenSecond (s : Bool) (j : ℕ) : Finset (Fin p.length) := by
  classical
  exact Finset.univ.filter (fun i => SecondPrefix s j (I (roles i).high))

noncomputable def countedZ (s : Bool) (j : ℕ) : Finset (Fin p.length) := by
  classical
  exact Finset.univ.filter (fun i => group i=s ∧ ZPrefix s j (I (roles i).high) ∧
    Uses I (XPlus s j) (roles i).xPartner)

noncomputable def countedY (s : Bool) (j : ℕ) : Finset (Fin p.length) := by
  classical
  exact Finset.univ.filter (fun i => group i=s ∧ I (roles i).high = .y s j ∧
    Uses I (XMinus s j) (roles i).xPartner ∧
    Uses I (fun u => u = .p s true) ((roles i).pPartner s))

noncomputable def bestUseSide (s : Bool) : Finset (Fin p.length) := by
  classical
  exact Finset.univ.filter (fun i => HighSide s (I (roles i).high) ∧
    Uses I (fun u => u = .boost .best) (roles i).dPartner)

noncomputable def inventory (m : ℕ) (pred : Item → Prop) : Finset Good := by
  classical
  exact (Finset.range m).filter (fun g => pred (I g))

private theorem first_side {s : Bool} {j : ℕ} {u : Item}
    (h : FirstPrefix s j u) : HighSide s u := by
  cases u <;> simp_all [FirstPrefix,HighSide]

private theorem second_side {s : Bool} {j : ℕ} {u : Item}
    (h : SecondPrefix s j u) : HighSide s u := by
  cases u <;> simp_all [SecondPrefix,HighSide]

/-- The two lower prefix counts on the actual retained triples.
Each comparison uses one common loss inventory and the same fixed
side's best-good bound, as in the manuscript. -/
theorem actual_two_prefix_counts (A : Frame) (m d : ℕ) (s : Bool)
    (j : ℕ) (hj : j < A.R) (valid : validAllocation m p = true)
    (disjoint : (flatten p).Nodup)
    (hItems : ∀ i g, g ∈ p.get i → (I g).valid A)
    (hScores : ∀ i, 0 ≤ tot ((p.get i).map I) (Item.score A (group i)))
    (loss best : ℕ)
    (hLoss : ((missingHigh I p roles m).filter (fun g => HighSide s (I g))).card ≤ loss)
    (hBest : (bestUseSide I p roles s).card ≤ best)
    (hPlus : (inventory I m (XPlus s j)).card = d)
    (hFirst : (inventory I m (XEarlier s j)).card+d ≤ (inventory I m (FirstPrefix s j)).card)
    (hSecond : (inventory I m (XEarlier s j)).card+2*d ≤ (inventory I m (SecondPrefix s j)).card) :
    d-(loss+best) ≤ (countedZ I p roles group s j).card ∧
      d-(loss+best) ≤ (countedY I p roles group s j).card := by
  classical
  let early := (Finset.univ : Finset (Fin p.length)).filter
    (fun i => Uses I (XEarlier s j) (roles i).xPartner)
  let plus := (Finset.univ : Finset (Fin p.length)).filter
    (fun i => Uses I (XPlus s j) (roles i).xPartner)
  let first := chosenFirst I p roles s j
  let second := chosenSecond I p roles s j
  let pool := inventory I m (fun u => u = .boost .best)
  let P := inventory I m (XEarlier s j)
  have hvalid (i : Fin p.length) : validBundle m (p.get i) = true :=
    List.all_eq_true.mp valid _ (List.get_mem _ _)
  have hOld (i : Fin p.length) (hi : i ∈ early) :
      ∃ g ∈ P, (roles i).xPartner = some g := by
    obtain ⟨g,hg,he⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((valid_mem (hvalid i)).2 g ((roles i).x_mem hg)),he⟩,hg⟩
  have hCurrent (i : Fin p.length) (hi : i ∈ plus) :
      ∃ g ∈ inventory I m (XPlus s j), (roles i).xPartner = some g := by
    obtain ⟨g,hg,he⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((valid_mem (hvalid i)).2 g ((roles i).x_mem hg)),he⟩,hg⟩
  have hX := (retained_role_injections I p disjoint roles).1
  have hE := PrefixCounts.charge_count early P (fun i => (roles i).xPartner) hOld hX
  have hP := PrefixCounts.charge_count plus (inventory I m (XPlus s j))
    (fun i => (roles i).xPartner) hCurrent hX
  have hFilter (q : Item → Prop) (hq : ∀ u, q u → HighSide s u) :
      (originalHigh I m).filter (fun g => q (I g)) = inventory I m q := by
    ext g
    simp only [originalHigh,inventory,Finset.mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    have hh := hq _ h.2
    cases he : I g <;> simp_all [HighSide,High]
  have hLo₁ := prefix_loss I p roles m (FirstPrefix s j) (fun _ => first_side) disjoint valid
  have hLo₂ := prefix_loss I p roles m (SecondPrefix s j) (fun _ => second_side) disjoint valid
  rw [hFilter _ (fun _ => first_side)] at hLo₁
  rw [hFilter _ (fun _ => second_side)] at hLo₂
  let bad := bestUseSide I p roles s
  have hOut₁ : first ⊆ early ∪ bad ∪ countedZ I p roles group s j := by
    intro i hi
    by_cases he : i ∈ early
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
    · by_cases hb : i ∈ bad
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
      · have hPr := (Finset.mem_filter.mp hi).2
        have hnB : ¬ Uses I (fun x => x = .boost .best) (roles i).dPartner := by
          intro h
          exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,first_side hPr,h⟩)
        have hnE : ¬ Uses I (XEarlier s j) (roles i).xPartner :=
          fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          first_prefix_forced A s (group i) j hj (roles i) (hItems i) (hScores i) hPr hnE hnB⟩)
  have hOut₂ : second ⊆ early ∪ bad ∪ plus ∪ countedY I p roles group s j := by
    intro i hi
    by_cases he : i ∈ early
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ he))
    · by_cases hb : i ∈ bad
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hb))
      · by_cases hp : i ∈ plus
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
        · have hPr := (Finset.mem_filter.mp hi).2
          have hnB : ¬ Uses I (fun x => x = .boost .best) (roles i).dPartner := by
            intro h
            exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,second_side hPr,h⟩)
          have hnE : ¬ Uses I (XEarlier s j) (roles i).xPartner :=
            fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
          have hnP : ¬ Uses I (XPlus s j) (roles i).xPartner :=
            fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            second_prefix_forced A s (group i) j hj (roles i) (hItems i) (hScores i)
              hPr hnE hnB hnP⟩)
  have h₁ := (Finset.card_le_card hOut₁).trans (Finset.card_union_le _ _)
  have h₂ := (Finset.card_le_card hOut₂).trans (Finset.card_union_le _ _)
  have h₃ := Finset.card_union_le early bad
  have h₄ := Finset.card_union_le (early ∪ bad) plus
  change first.card ≤ _ at h₁
  change second.card ≤ _ at h₂
  change (inventory I m (FirstPrefix s j)).card ≤ first.card + _ at hLo₁
  change (inventory I m (SecondPrefix s j)).card ≤ second.card + _ at hLo₂
  omega

end MMS
