import RB_RandomBases.Proofs.UniformTransitions

namespace BasisExchange.RB

open scoped BigOperators Classical
noncomputable section

variable {Ω O H : Type}

def revealFiber (samples : Finset Ω) (observe : Ω → O) (o : O) : Finset Ω :=
  samples.filter fun x => observe x = o

theorem revealFiber_nonempty {samples : Finset Ω} {observe : Ω → O} {o : O}
    (ho : o ∈ samples.image observe) :
    (revealFiber samples observe o).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ho
  exact ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩

private theorem revealFiber_disjoint (samples : Finset Ω) (observe : Ω → O) :
    (samples.image observe : Set O).PairwiseDisjoint (revealFiber samples observe) := by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro x ha hb
  exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

theorem revealFiber_union (samples : Finset Ω) (observe : Ω → O) :
    (samples.image observe).biUnion (revealFiber samples observe) = samples := by
  ext x
  constructor
  · rintro hx
    obtain ⟨o,_,hm⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hm).1
  · intro hx
    exact Finset.mem_biUnion.mpr ⟨observe x,Finset.mem_image_of_mem _ hx,
      Finset.mem_filter.mpr ⟨hx,rfl⟩⟩

theorem revealFiber_card_sum (samples : Finset Ω) (observe : Ω → O) :
    ∑ o ∈ samples.image observe, (revealFiber samples observe o).card = samples.card := by
  rw [← Finset.card_biUnion (revealFiber_disjoint samples observe),revealFiber_union]

theorem revealFiber_event_sum (samples event : Finset Ω) (observe : Ω → O) :
    ∑ o ∈ samples.image observe, (revealFiber samples observe o ∩ event).card =
      (samples ∩ event).card := by
  have hd : (samples.image observe : Set O).PairwiseDisjoint
      (fun o => revealFiber samples observe o ∩ event) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp (revealFiber_disjoint samples observe ha hb hab))
      (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
  rw [← Finset.card_biUnion hd]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨o,_,hm⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).1,
      (Finset.mem_inter.mp hm).2⟩
  · intro hx
    obtain ⟨hS,hE⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_biUnion.mpr ⟨observe x,Finset.mem_image_of_mem _ hS,
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hS,rfl⟩,hE⟩⟩

private def observationIndex (samples : Finset Ω) (observe : Ω → O) :
    Fin (samples.image observe).card ≃ (samples.image observe : Finset O) :=
  (finCongr (by simp)).trans (Fintype.equivFin _).symm

/-- A reveal branch occurs once per possible observed value. Its
weight is the size of the corresponding child fiber divided by the
size of the parent fiber. -/
def revealBranches (parent samples : Finset Ω) (observe : Ω → O)
    (next : (samples.image observe : Finset O) → H) : Branches H where
  count := (samples.image observe).card
  history i := next (observationIndex samples observe i)
  weight i := ((revealFiber samples observe (observationIndex samples observe i).val).card : ℝ) /
    parent.card
  nonnegative _ := by positivity

theorem revealBranches_expect (parent samples : Finset Ω) (observe : Ω → O)
    (next : (samples.image observe : Finset O) → H) (v : H → ℝ) :
    (revealBranches parent samples observe next).expect v =
      ∑ o : (samples.image observe : Finset O),
        ((revealFiber samples observe o.val).card : ℝ) / parent.card * v (next o) := by
  exact Fintype.sum_equiv (observationIndex samples observe) _ _ (fun _ => rfl)

theorem revealBranches_mass (parent samples : Finset Ω) (observe : Ω → O)
    (next : (samples.image observe : Finset O) → H) :
    (revealBranches parent samples observe next).mass = (samples.card : ℝ)/parent.card := by
  have h : (revealBranches parent samples observe next).mass =
      (revealBranches parent samples observe next).expect (fun _ => 1) := by
    simp [Branches.mass,Branches.expect]
  rw [h,revealBranches_expect]
  simp only [mul_one]
  rw [← Finset.sum_div,← Nat.cast_sum,Finset.sum_coe_sort,revealFiber_card_sum]

/-- Averaging the conditional failure fractions on the child histories
gives the original failing mass of these branches. This is the exact
counting step needed to apply the history recurrence to an execution. -/
theorem revealBranches_failure (parent samples fail : Finset Ω) (observe : Ω → O)
    (next : (samples.image observe : Finset O) → H) (failure : H → ℝ)
    (h : ∀ o : (samples.image observe : Finset O),
      failure (next o) = ((revealFiber samples observe o.val ∩ fail).card : ℝ) /
        (revealFiber samples observe o.val).card) :
    (revealBranches parent samples observe next).expect failure =
      ((samples ∩ fail).card : ℝ) / parent.card := by
  rw [revealBranches_expect]
  simp_rw [h]
  have he (o : (samples.image observe : Finset O)) :
      ((revealFiber samples observe o.val).card : ℝ) / parent.card *
        (((revealFiber samples observe o.val ∩ fail).card : ℝ) /
          (revealFiber samples observe o.val).card) =
      ((revealFiber samples observe o.val ∩ fail).card : ℝ) / parent.card := by
    have hp : (0 : ℝ) < (revealFiber samples observe o.val).card := by
      exact_mod_cast Finset.card_pos.mpr (revealFiber_nonempty o.property)
    by_cases hn : (parent.card : ℝ) = 0
    · simp [hn]
    · field_simp [hn,hp.ne']
  simp_rw [he]
  rw [← Finset.sum_div,← Nat.cast_sum,Finset.sum_coe_sort,revealFiber_event_sum]

/-- An observed history that contains all data read by a deterministically
tie-broken turn determines its transition class. -/
theorem revealFiber_constant_turn {J : Type} [LinearOrder J] (samples : Finset Ω)
    (observe : Ω → O) (eligible : O → J → Bool) (ordinary spare : Finset J)
    (o : O) (x y : Ω) (hx : x ∈ revealFiber samples observe o)
    (hy : y ∈ revealFiber samples observe o) :
    ordinaryTurn ordinary spare (eligible (observe x)) =
      ordinaryTurn ordinary spare (eligible (observe y)) := by
  rw [(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2]

end
end BasisExchange.RB
