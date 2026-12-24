import ConditionalKolmogorov.NamedViews

namespace ConditionalKolmogorov

open scoped Classical

variable {Ω V I : Type*} [Fintype Ω] [Fintype V] [Fintype I]

noncomputable def viewMass (P : Ω → ℝ) (view : Ω → V) (v : V) : ℝ :=
  ∑ ω, if view ω = v then P ω else 0

noncomputable def viewTargetMass (P : Ω → ℝ) (view : Ω → V) (target : Ω → Str)
    (v : V) (b : Str) : ℝ :=
  ∑ ω, if view ω = v ∧ target ω = b then P ω else 0

/-- UNCHECKED. Integrate a one-view bad event over any finite collection
of possible view keys and over its actual finite target domain. -/
theorem posterior_bad_average (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hs : ∑ ω, P ω = 1)
    (view : Ω → V) (target : Ω → Str) (S : V → Finset Str)
    (bad : V → Str → Prop) (ε : ℝ)
    (hdom : ∀ ω, 0 < P ω → target ω ∈ S (view ω))
    (hcond : ∀ v, 0 < viewMass P view v →
      (∑ b ∈ (S v).filter (bad v),viewTargetMass P view target v b) /
        viewMass P view v ≤ ε) :
    (∑ ω, if bad (view ω) (target ω) then P ω else 0) ≤ ε := by
  classical
  let w := viewMass P view
  let q (v : V) := ∑ b ∈ (S v).filter (bad v),viewTargetMass P view target v b
  have hw (v : V) : 0 ≤ w v := Finset.sum_nonneg fun ω _ => by
    unfold w viewMass
    split <;> simp [hP ω]
  have hsum : ∑ v, w v = 1 := by
    unfold w viewMass
    rw [Finset.sum_comm]
    simpa using hs
  have hpoint (v : V) : q v ≤ w v*ε := by
    rcases (hw v).eq_or_lt with hzero | hpos
    · have hz : q v = 0 := by
        unfold q viewTargetMass
        apply Finset.sum_eq_zero
        intro b _
        have hh : (∑ ω, if view ω = v ∧ target ω = b then P ω else 0) ≤ w v := by
          unfold w viewMass
          apply Finset.sum_le_sum
          intro ω _
          by_cases h : view ω = v <;> simp [h,hP ω]
        exact le_antisymm (hh.trans_eq hzero.symm)
          (Finset.sum_nonneg fun ω _ => by split <;> simp [hP ω])
      rw [hz,← hzero,zero_mul]
    · exact (div_le_iff₀ hpos).mp (hcond v hpos) |>.trans_eq (mul_comm _ _)
  have hexpand :
      (∑ ω, if bad (view ω) (target ω) then P ω else 0) = ∑ v, q v := by
    unfold q viewTargetMass
    have hswap (v : V) :
        (∑ b ∈ (S v).filter (bad v), ∑ ω, if view ω = v ∧ target ω = b then P ω else 0) =
          ∑ ω, ∑ b ∈ (S v).filter (bad v), if view ω = v ∧ target ω = b then P ω else 0 :=
      Finset.sum_comm
    simp only [hswap]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hp : P ω = 0
    · simp [hp]
    · have hpos : 0 < P ω := lt_of_le_of_ne (hP ω) (Ne.symm hp)
      rw [Finset.sum_eq_single (view ω)]
      · by_cases hb : bad (view ω) (target ω)
        · rw [if_pos hb,Finset.sum_eq_single_of_mem (target ω)
            (Finset.mem_filter.mpr ⟨hdom ω hpos,hb⟩)]
          · simp
          · intro b _ hne
            simp [Ne.symm hne]
        · rw [if_neg hb]
          symm
          apply Finset.sum_eq_zero
          intro b hb'
          have hn : target ω ≠ b := fun he => hb (he ▸ (Finset.mem_filter.mp hb').2)
          simp [hn]
      · intro v _ hne
        simp [Ne.symm hne]
      · simp
  calc
    _ = ∑ v, q v := hexpand
    _ ≤ ∑ v, w v*ε := Finset.sum_le_sum (fun v _ => hpoint v)
    _ = ε := by rw [← Finset.sum_mul,hsum,one_mul]

/-- UNCHECKED. Simultaneous transfer only uses the integer rank
identity on supported draws. Impossible modified-experiment draws do
not impose a rank condition. -/
theorem comparison_probability_on_support (original modified : Ω → ℝ)
    (hm₀ : ∀ ω, 0 ≤ modified ω) (ho : ∑ ω, original ω = 1) (hm : ∑ ω, modified ω = 1)
    (complexity rank : Ω → I → ℤ) (admissible : I → I → Prop) (gain : I → I → ℤ)
    (t c : ℤ) (ε : ℝ)
    (hrank : ∀ ω, 0 < modified ω → ∀ a d, admissible a d → rank ω a-rank ω d = gain a d)
    (hbad : ∀ i, (∑ ω, if ¬ (-t ≤ complexity ω i-rank ω i ∧
        complexity ω i-rank ω i ≤ c) then modified ω else 0) ≤ ε) :
    (∑ ω, if ∃ a d, admissible a d ∧
        t+c < |complexity ω a-complexity ω d-gain a d| then original ω else 0) ≤
      (Fintype.card I : ℝ)*ε+variation original modified := by
  classical
  let E (ω : Ω) := ∃ a d, admissible a d ∧
    t+c < |complexity ω a-complexity ω d-gain a d|
  let bad (i : I) (ω : Ω) := ¬ (-t ≤ complexity ω i-rank ω i ∧ complexity ω i-rank ω i ≤ c)
  have hmod : (∑ ω, if E ω then modified ω else 0) ≤ (Fintype.card I : ℝ)*ε := by
    apply (Finset.sum_le_sum (fun ω _ => ?_)).trans
      (catalogue_union_bound modified hm₀ bad ε hbad)
    by_cases hp : modified ω = 0
    · simp [hp]
    · have hpos := lt_of_le_of_ne (hm₀ ω) (Ne.symm hp)
      by_cases he : E ω
      · have hb : ∃ i, bad i ω := by
          by_contra hn
          push_neg at hn
          obtain ⟨a,d,ha,hgap⟩ := he
          have hlo (i) := (not_not.mp (hn i)).1
          have hhi (i) := (not_not.mp (hn i)).2
          exact (not_lt_of_ge (comparison_window _ _ t c hlo hhi a d _ (hrank ω hpos a d ha))) hgap
        simp [he,hb]
      · by_cases hb : ∃ i, bad i ω <;> simp [he,hb,hm₀ ω]
  have htv := event_difference_le_variation original modified ho hm E
  change (∑ ω, if E ω then original ω else 0) ≤ _
  linarith

/-- UNCHECKED. Apply the exact tier bound and average all view keys. The
conditional table identity is the bridge supplied by the concrete product
experiment, including the zero-probability view cases. -/
theorem posterior_catalogue_tail (U : OptimalComputer) :
    ∃ c : ℕ, ∀ (e t : ℕ) (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hs : ∑ ω, P ω = 1)
      (view : Ω → V) (target : Ω → Str) (gs : V → List ViewGroup),
      let rows (v : V) := (gs v).flatMap (modifiedGroupScores e)
      (∀ ω, 0 < P ω → (target ω).length = (rows (view ω)).length) →
      (∀ v, ∀ a ∈ rows v, 0 < a.1+a.2) →
      (∀ v b, b.length = (rows v).length → 0 < viewMass P view v →
        viewTargetMass P view target v b/viewMass P view v = rationalPosterior (rows v) b) →
      let error (ω : Ω) : ℤ :=
        (C U.run (target ω) (encodeModifiedView e (gs (view ω))) : ℤ) -
          blog (scoreEndRank (rows (view ω)) (target ω))
      (∑ ω, if ¬ (-(t : ℤ) ≤ error ω ∧ error ω ≤ c) then P ω else 0) ≤ (1:ℝ)/2^t := by
  obtain ⟨c,hc⟩ := modified_view_tier U
  refine ⟨c,fun e t P hP hs view target gs hlen hrows hcond => ?_⟩
  let rows (v : V) := (gs v).flatMap (modifiedGroupScores e)
  let S (v : V) := (posteriorWords (rows v).length).toFinset
  let bad (v : V) (b : Str) :=
    ¬ (-(t : ℤ) ≤ (C U.run b (encodeModifiedView e (gs v)) : ℤ)-blog (scoreEndRank (rows v) b) ∧
      (C U.run b (encodeModifiedView e (gs v)) : ℤ)-blog (scoreEndRank (rows v) b) ≤ c)
  apply posterior_bad_average P hP hs view target S bad (1/2^t)
  · intro ω hω
    exact List.mem_toFinset.mpr ((mem_posteriorWords _ _).mpr (hlen ω hω))
  · intro v hv
    rw [Finset.sum_div]
    have hcast :
        (∑ b ∈ (S v).filter (bad v), viewTargetMass P view target v b/viewMass P view v) =
          ∑ b ∈ (S v).filter (bad v), (rationalPosterior (rows v) b : ℝ) := by
      apply Finset.sum_congr rfl
      intro b hb
      exact hcond v b ((mem_posteriorWords _ _).mp (List.mem_toFinset.mp (mem_filter.mp hb).1)) hv
    rw [hcast]
    exact_mod_cast (hc e t (gs v) (hrows v))

end ConditionalKolmogorov
