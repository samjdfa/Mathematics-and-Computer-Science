import ConditionalKolmogorov.CircuitView
import ConditionalKolmogorov.Window

namespace ConditionalKolmogorov

open scoped Classical

variable {I O : Type*} [Fintype I] [Fintype O]

/-- UNCHECKED. Independent fair labels passed through the visible
channels. Hiding a coordinate sums its observation out of this law. -/
noncomputable def viewedJoint (visible : I → Bool) (P : I → Bool → O → ℝ)
    (b : I → Bool) (o : I → O) : ℝ :=
  ∏ i, (if visible i then P i (b i) (o i) else ∑ y, P i (b i) y)/2

noncomputable def viewedMarginal (visible : I → Bool) (P : I → Bool → O → ℝ)
    (o : I → O) : ℝ :=
  ∑ b : I → Bool, viewedJoint visible P b o

/-- UNCHECKED. The likelihood at a fixed view normalizes coordinate by
coordinate. In particular, choosing which coordinates are hidden adds no
constraint on the hidden labels for a fixed view. -/
theorem viewedMarginal_product (visible : I → Bool) (P : I → Bool → O → ℝ)
    (hP : ∀ i a, ∑ y, P i a y = 1) (o : I → O) :
    viewedMarginal visible P o =
      ∏ i, if visible i then (P i false (o i)+P i true (o i))/2 else 1 := by
  unfold viewedMarginal viewedJoint
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases h : visible i <;> simp [h,hP,Fintype.sum_bool,add_div,add_comm] <;> norm_num

theorem viewedPosterior_factor (visible : I → Bool) (P : I → Bool → O → ℝ)
    (hP : ∀ i a, ∑ y, P i a y = 1) (b : I → Bool) (o : I → O) :
    viewedJoint visible P b o / viewedMarginal visible P o =
      ∏ i, if visible i then P i (b i) (o i)/(P i false (o i)+P i true (o i)) else 1/2 := by
  rw [viewedMarginal_product visible P hP,viewedJoint,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : visible i <;> simp [h,hP,div_div_div_cancel_right₀] <;> norm_num

/-- UNCHECKED. Low modifications use the same observation law on both
labels and contribute a fair posterior on every supported observation. -/
theorem low_posterior (P : Bool → O → ℝ) (o : O) (b : Bool)
    (h : P false o+P true o ≠ 0) :
    let M := (P false o+P true o)/2
    M/(M+M) = (1:ℝ)/2 := by
  dsimp
  field_simp [h]
  <;> ring

/-- UNCHECKED. Conditioning a high channel on correct decoding makes the
label a deterministic function of every supported observation. -/
theorem high_posterior (P : Bool → O → ℝ) (guess : O → Bool)
    (o : O) (b : Bool) (h : P (guess o) o ≠ 0) :
    let J (a : Bool) := if guess o = a then P a o else 0
    J b/(J false+J true) = if b = guess o then 1 else 0 := by
  cases hg : guess o <;> cases b <;>
    simp_all [div_self]

/-- UNCHECKED. Where a promised channel changes visibility, the only
possible change in the number of fair coordinates comes from a high
channel. The same intermediate observations cancel from the rank factor. -/
theorem fair_coordinate_difference (middle high A D : Finset I)
    (hdis : Disjoint middle high)
    (hm : A ∩ middle = D ∩ middle) :
    ((Fintype.card I - (A ∩ middle).card - (A ∩ high).card : ℕ) : ℤ) -
      (Fintype.card I - (D ∩ middle).card - (D ∩ high).card : ℕ) =
      ((D ∩ high).card : ℤ)-(A ∩ high).card := by
  have hb (S : Finset I) : (S ∩ middle).card+(S ∩ high).card ≤ Fintype.card I := by
    have hd : Disjoint (S ∩ middle) (S ∩ high) := hdis.mono
      (fun _ hz => (Finset.mem_inter.mp hz).2) (fun _ hz => (Finset.mem_inter.mp hz).2)
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_univ _
  have h₁ := hb A
  have h₂ := hb D
  have he := congrArg Finset.card hm
  omega

noncomputable def acceptGuessMass (P : Bool → O → ℝ) (a : Bool) : ℝ :=
    ∑ o, if likelyBit (P false) (P true) o = a then P a o else 0

noncomputable def conditionedHigh (P : Bool → O → ℝ) (a : Bool) (o : O) : ℝ :=
  if likelyBit (P false) (P true) o = a then P a o/acceptGuessMass P a else 0

theorem guess_mass_le_one (P : Bool → O → ℝ) (hP : ∀ a o, 0 ≤ P a o)
    (hS : ∀ a, ∑ o, P a o = 1) (a : Bool) : acceptGuessMass P a ≤ 1 := by
  rw [← hS a]
  exact Finset.sum_le_sum fun o _ => by unfold acceptGuessMass; split <;> simp [hP a o]

theorem guess_mass_error (P : Bool → O → ℝ) (hS : ∀ a, ∑ o, P a o = 1) :
    acceptGuessMass P false+acceptGuessMass P true =
      1+variation (P false) (P true) := by
  have he := likelyBit_error (P false) (P true) (hS false) (hS true)
  have hpoint (o : O) :
      (if likelyBit (P false) (P true) o then P false o/2 else P true o/2) =
        (P false o+P true o -
          ((if likelyBit (P false) (P true) o = false then P false o else 0)+
           (if likelyBit (P false) (P true) o = true then P true o else 0)) / 2 := by
    cases h : likelyBit (P false) (P true) o <;> simp [h] <;> ring
  simp only [hpoint,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,hS,
    ← acceptGuessMass] at he
  linarith

/-- UNCHECKED. The two high-channel conditioning events both have
positive mass, whenever the input pair has positive variation. -/
theorem guess_mass_pos (P : Bool → O → ℝ) (hP : ∀ a o, 0 ≤ P a o)
    (hS : ∀ a, ∑ o, P a o = 1) (hΔ : 0 < variation (P false) (P true)) (a : Bool) :
    0 < acceptGuessMass P a := by
  have he := guess_mass_error P hS
  have h₀ := guess_mass_le_one P hP hS false
  have h₁ := guess_mass_le_one P hP hS true
  cases a <;> linarith

theorem conditionedHigh_sum (P : Bool → O → ℝ) (a : Bool) (ha : 0 < acceptGuessMass P a) :
    (∑ o, conditionedHigh P a o) = 1 := by
  unfold conditionedHigh
  simp only [← ite_div,zero_div,← Finset.sum_div,← acceptGuessMass,div_self ha.ne']

/-- UNCHECKED. The high replacement has exactly the probability of a
wrong maximum-likelihood label as its total variation cost. -/
theorem variation_high_channel (P : Bool → O → ℝ) (hP : ∀ a o, 0 ≤ P a o)
    (hS : ∀ a, ∑ o, P a o = 1) (hΔ : 0 < variation (P false) (P true)) :
    variation (fun z : Bool × O => P z.1 z.2/2)
      (fun z => conditionedHigh P z.1 z.2/2) =
      (1-variation (P false) (P true))/2 := by
  have hc (a : Bool) := variation_condition (P a)
    (fun o => likelyBit (P false) (P true) o = a) (hP a) (hS a)
    (guess_mass_pos P hP hS hΔ a)
  have he : variation (fun z : Bool × O => P z.1 z.2/2)
      (fun z => conditionedHigh P z.1 z.2/2) =
        (variation (P false) (conditionedHigh P false)+
          variation (P true) (conditionedHigh P true))/2 := by
    unfold variation
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [← sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← Finset.sum_div]
  rw [he,show variation (P false) (conditionedHigh P false) = 1-acceptGuessMass P false from hc false,
    show variation (P true) (conditionedHigh P true) = 1-acceptGuessMass P true from hc true]
  linarith [guess_mass_error P hS]

/-- UNCHECKED. A finite independent product costs at most the sum of
its one-coordinate replacement distances. -/
theorem variation_fin_product_le {X : Type*} [Fintype X] (n : ℕ)
    (P Q : Fin n → X → ℝ) (hP : ∀ i x, 0 ≤ P i x) (hQ : ∀ i x, 0 ≤ Q i x)
    (hPS : ∀ i, ∑ x, P i x = 1) (hQS : ∀ i, ∑ x, Q i x = 1) :
    variation (fun z : Fin n → X => ∏ i, P i (z i))
      (fun z => ∏ i, Q i (z i)) ≤ ∑ i, variation (P i) (Q i) := by
  classical
  induction n with
  | zero => simp [variation]
  | succ n ih =>
      let e : X × (Fin n → X) ≃ (Fin (n+1) → X) :=
        ⟨fun p => Fin.cons p.1 p.2,fun z => (z 0,Fin.tail z),by intro p; simp,Fin.cons_self_tail⟩
      let R (z : Fin n → X) := ∏ i, P i.succ (z i)
      let S (z : Fin n → X) := ∏ i, Q i.succ (z i)
      have hR : ∀ z, 0 ≤ R z := fun z => Finset.prod_nonneg fun i _ => hP i.succ _
      have hRS : ∑ z, R z = 1 := by
        unfold R
        rw [← Fintype.prod_sum]
        simp [hPS]
      have heq :
          variation (fun z : Fin (n+1) → X => ∏ i, P i (z i))
            (fun z => ∏ i, Q i (z i)) =
          variation (fun z : X × (Fin n → X) => P 0 z.1*R z.2)
            (fun z => Q 0 z.1*S z.2) := by
        unfold variation
        congr 1
        apply Fintype.sum_equiv e.symm
        intro z
        obtain ⟨p,rfl⟩ := e.surjective z
        simp [e,R,S,Fin.prod_univ_succ]
      rw [heq,Fin.sum_univ_succ]
      apply (variation_product_le (P 0) (Q 0) R S (hQ 0) hR (hQS 0) hRS).trans
      exact add_le_add_left (ih (fun i => P i.succ) (fun i => Q i.succ)
        (fun i => hP i.succ) (fun i => hQ i.succ) (fun i => hPS i.succ) (fun i => hQS i.succ)) _

/-- UNCHECKED. Hiding an observation records none with mass one after
marginalizing it out, so conditioning on the entire named view is normalized. -/
noncomputable def visibleEmission (visible : Bool) (P : O → ℝ) (o : Option O) : ℝ :=
  match o with
  | none => if visible then 0 else ∑ y, P y
  | some y => if visible then P y else 0

theorem visibleEmission_sum (visible : Bool) (P : O → ℝ) :
    ∑ o, visibleEmission visible P o = ∑ o, P o := by
  rw [Fintype.sum_option]
  cases visible <;> simp [visibleEmission]

/-- UNCHECKED. The observation sent to a named view uses the original
observation at visible coordinates and the single hidden tag elsewhere. -/
def maskedObservation (visible : I → Bool) (o : I → O) : I → Option O :=
  fun i => if visible i then some (o i) else none

noncomputable def experimentMass (P : I → Bool → O → ℝ)
    (b : I → Bool) (o : I → O) : ℝ :=
  ∏ i, P i (b i) (o i)/2

/-- UNCHECKED. Marginalizing the actual product sampler over the hidden
observations gives the named view's joint label mass exactly. -/
theorem masked_joint_mass (P : I → Bool → O → ℝ) (visible : I → Bool)
    (b : I → Bool) (v : I → Option O) :
    (∑ o, if maskedObservation visible o = v then experimentMass P b o else 0) =
      ∏ i, visibleEmission (visible i) (P i (b i)) (v i)/2 := by
  classical
  have hfactor (i : I) :
      ∑ o, if (if visible i then some o else none) = v i then P i (b i) o/2 else 0 =
        visibleEmission (visible i) (P i (b i)) (v i)/2 := by
    cases hi : visible i <;> cases hv : v i with
    | none => simp [hi,visibleEmission,← Finset.sum_div]
    | some x =>
        simp [hi,visibleEmission,Option.some.injEq]
  simp only [← hfactor,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro o _
  have he : maskedObservation visible o = v ↔
      ∀ i, (if visible i then some (o i) else none) = v i := funext_iff
  by_cases h : maskedObservation visible o = v
  · simp only [if_pos h,experimentMass]
    exact Finset.prod_congr rfl fun i _ => (if_pos (he.mp h i)).symm
  · rw [if_neg h]
    have h' : ∃ i, (if visible i then some (o i) else none) ≠ v i := by
      by_contra hn
      push_neg at hn
      exact h (he.mpr hn)
    obtain ⟨i,hi⟩ := h'
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- UNCHECKED. The normalized product formula holds for the actual
pushforward of the sampler, including malformed tags of probability zero
by the field convention for zero denominators. -/
theorem masked_posterior_mass (P : I → Bool → O → ℝ) (visible : I → Bool)
    (b : I → Bool) (v : I → Option O) :
    let joint (a : I → Bool) :=
      ∑ o, if maskedObservation visible o = v then experimentMass P a o else 0
    joint b/(∑ a, joint a) =
      ∏ i, (visibleEmission (visible i) (P i (b i)) (v i))/
        (visibleEmission (visible i) (P i false) (v i) +
          visibleEmission (visible i) (P i true) (v i)) := by
  dsimp only
  simp only [masked_joint_mass,← Fintype.prod_sum,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool,← add_div]
  exact div_div_div_cancel_right₀ _ _ (by norm_num : (2 : ℝ) ≠ 0)

theorem masked_view_probability (P : I → Bool → O → ℝ) (visible : I → Bool)
    (v : I → Option O) :
    (∑ a : I → Bool, ∑ o, if maskedObservation visible o = v then experimentMass P a o else 0) =
      ∏ i, (visibleEmission (visible i) (P i false) (v i) +
        visibleEmission (visible i) (P i true) (v i))/2 := by
  simp only [masked_joint_mass,← Fintype.prod_sum,Fintype.sum_bool,add_div]

end ConditionalKolmogorov
