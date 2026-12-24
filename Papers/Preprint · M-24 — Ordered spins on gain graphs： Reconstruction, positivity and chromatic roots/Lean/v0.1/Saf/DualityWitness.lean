import Saf.ProfileRecovery

open scoped BigOperators

namespace Saf

variable {Q G : Type*} [Fintype Q] [PartialOrder Q] [DecidableLE Q] [Group G]

/-- A permutation of a finite poset cannot strictly raise a point if
it raises every point weakly. Count sizes of principal ideals. -/
theorem permutation_eq_id_of_le (σ : Equiv.Perm Q) (h : ∀ x, x ≤ σ x) :
    ∀ x, σ x = x := by
  classical
  let down (x : Q) := Finset.univ.filter (fun y => y ≤ x)
  have hmono (x : Q) : (down x).card ≤ (down (σ x)).card :=
    Finset.card_le_card (by intro y hy; exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.trans (h x)⟩)
  have hsum : (∑ x : Q, (down x).card) = ∑ x : Q, (down (σ x)).card :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  intro x
  by_contra hx
  have hstrict : (down x).card < (down (σ x)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.trans (h x)⟩
    · intro he
      have hm : σ x ∈ down x := he.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
      exact hx (le_antisymm (Finset.mem_filter.mp hm).2 (h x))
  exact (ne_of_lt (Finset.sum_lt_sum (fun i _ => hmono i) ⟨x,Finset.mem_univ _,hstrict⟩)) hsum

theorem weakly_ordered_permutations_eq (π σ : Equiv.Perm Q) (h : ∀ x, π x ≤ σ x) :
    π = σ := by
  apply Equiv.ext
  intro x
  have hp (y : Q) : y ≤ (π.symm.trans σ) y := by
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using h (π.symm y)
  have he := permutation_eq_id_of_le (π.symm.trans σ) hp (π x)
  simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using he.symm

/-- Reversing all comparisons on a finite poset also reflects
comparisons: the induced injection of the set of comparable pairs is
a bijection of that same set. -/
theorem antitone_permutation_reflects (τ : Equiv.Perm Q)
    (h : ∀ x y, x ≤ y → τ y ≤ τ x) : ∀ x y, τ y ≤ τ x ↔ x ≤ y := by
  classical
  let pairs : Finset (Q × Q) := Finset.univ.filter (fun p => p.1 ≤ p.2)
  let e : (Q × Q) ≃ (Q × Q) := (Equiv.prodComm Q Q).trans (τ.prodCongr τ)
  have hsub : pairs.map e.toEmbedding ⊆ pairs := by
    intro p hp
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h _ _ (Finset.mem_filter.mp hp).2⟩
  have he : pairs.map e.toEmbedding = pairs :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map])
  intro x y
  refine ⟨?_, h x y⟩
  intro hw
  have hm : e (x,y) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
  rw [← he] at hm
  obtain ⟨p,hp,hh⟩ := Finset.mem_map.mp hm
  have hxy := e.injective hh
  exact hxy ▸ (Finset.mem_filter.mp hp).2

/-- The two permutations found by the bipartite tests coincide and
the gain inequalities become equivariance on the generating set. -/
theorem duality_from_two_permutations (A : RightAction G Q) (S : Set G)
    (hgen : Subgroup.closure S = ⊤) (σ π : Equiv.Perm Q)
    (hcmp : ∀ x y, x ≤ y → π y ≤ σ x)
    (hgain : ∀ g ∈ S, ∀ x, A.act (π (A.act x g)) g⁻¹ ≤ σ x) :
    ∃ τ : Duality A, τ.equiv = σ := by
  have he : π = σ := weakly_ordered_permutations_eq π σ (fun x => hcmp x x le_rfl)
  subst π
  let C : Subgroup G :=
    { carrier := {g | ∀ x, σ (A.act x g) = A.act (σ x) g}
      one_mem' := by intro x; simp [A.act_one]
      mul_mem' := by
        intro g h hg hh x
        change σ (A.act x (g*h)) = A.act (σ x) (g*h)
        rw [← A.act_mul, hh, hg, A.act_mul]
      inv_mem' := by
        intro g hg x
        change σ (A.act x g⁻¹) = A.act (σ x) g⁻¹
        have h := congrArg (fun y => A.act y g⁻¹) (hg (A.act x g⁻¹))
        simpa only [A.act_mul,inv_mul_cancel,A.act_one,mul_inv_cancel] using h.symm }
  have hS : S ⊆ C := by
    intro g hg x
    let τ : Equiv.Perm Q := (A.translate g).trans (σ.trans (A.translate g⁻¹))
    have hτ : ∀ x, τ x ≤ σ x := hgain g hg
    have heq := Equiv.congr_fun (weakly_ordered_permutations_eq τ σ hτ) x
    have hx := congrArg (fun y => A.act y g) heq
    change A.act (A.act (σ (A.act x g)) g⁻¹) g = A.act (σ x) g at hx
    simpa only [A.act_mul,inv_mul_cancel,A.act_one] using hx
  have hC : (⊤ : Subgroup G) ≤ C := hgen ▸ Subgroup.closure_le.mpr hS
  refine ⟨⟨σ,?_ ,?_⟩,rfl⟩
  · intro x y
    exact (antitone_permutation_reflects σ hcmp y x)
  · intro x g
    exact hC (show g ∈ (⊤ : Subgroup G) from trivial) x

private theorem interval_size_pos_iff (x y : Q) : 0 < intervalSize x y ↔ x ≤ y := by
  classical
  rw [intervalSize, Fintype.card_pos_iff]
  exact ⟨fun ⟨p⟩ => p.property.1.trans p.property.2,fun h => ⟨⟨x,le_rfl,h⟩⟩⟩

private theorem powers_strict_below {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (k : ℕ) (hk : 0 < k) :
    u^k < 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pow_succ]
    have hp : u^k ≤ 1 := by
      cases k with
      | zero => simp
      | succ k => exact (ih (Nat.succ_pos _)).le
    exact ((mul_le_mul_of_nonneg_right hp h0).trans_lt (by simpa using h1))

private theorem powers_strict_above {u : ℝ} (hu : 1 < u) (k : ℕ) (hk : 0 < k) :
    1 < u^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pow_succ]
    have hp : 1 ≤ u^k := by
      cases k with
      | zero => simp
      | succ k => exact (ih (Nat.succ_pos _)).le
    have hm := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ u)
    linarith

noncomputable def testSign (u : ℝ) : ℝ := if u < 1 then -1 else 1

noncomputable def intervalFactor (u : ℝ) (x y : Q) : ℝ :=
  testSign u * (u^(intervalSize x y) - 1)

private theorem factor_pos_iff {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≠ 1) (x y : Q) :
    0 < intervalFactor u x y ↔ x ≤ y := by
  by_cases hxy : x ≤ y
  · have hk := (interval_size_pos_iff x y).mpr hxy
    refine iff_of_true ?_ hxy
    by_cases hu : u < 1
    · have hp := powers_strict_below hu0 hu _ hk
      simp only [intervalFactor,testSign,if_pos hu,neg_mul,one_mul]
      linarith
    · have hlt : 1 < u := lt_of_le_of_ne (le_of_not_gt hu) hu1.symm
      have hp := powers_strict_above hlt _ hk
      simpa [intervalFactor,testSign,hu] using sub_pos.mpr hp
  · have hk : intervalSize x y = 0 := by
      by_contra hn
      exact hxy ((interval_size_pos_iff x y).mp (Nat.pos_of_ne_zero hn))
    simp [intervalFactor,hxy,hk]

private theorem factor_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≠ 1) (x y : Q) :
    0 ≤ intervalFactor u x y := by
  by_cases h : x ≤ y
  · exact ((factor_pos_iff hu0 hu1 x y).mpr h).le
  · have hk : intervalSize x y = 0 := by
      by_contra hn
      exact h ((interval_size_pos_iff x y).mp (Nat.pos_of_ne_zero hn))
    simp [intervalFactor,hk]

/-- The arc list in the injective bipartite test: one test per
comparable pair and one per generator/point pair. -/
abbrev Tests (S : Finset G) (Q : Type*) [PartialOrder Q] :=
  {p : Q × Q // p.1 ≤ p.2} ⊕ (S × Q)

def testArc (A : RightAction G Q) (S : Finset G) (p : Tests S Q) : Q × Q × G :=
  p.elim (fun r => (r.val.1,r.val.2,1)) (fun r => (r.2,A.act r.2 r.1.val,r.1.val))

noncomputable def testSum (A : RightAction G Q) (S : Finset G) (u : ℝ) (reverse : Bool) : ℝ := by
  classical
  exact ∑ p : Equiv.Perm Q × Equiv.Perm Q, ∏ a : Tests S Q,
    let r := testArc A S a
    if reverse then intervalFactor u (A.act (p.2 r.2.1) r.2.2⁻¹) (p.1 r.1)
    else intervalFactor u (A.act (p.1 r.1) r.2.2) (p.2 r.2.1)

/-- From equality on the injective bipartite witness test, obtain an
equivariant order duality. The path replacement argument in the
paper supplies this equality from connected simple input tests. -/
theorem reversal_from_injective_test (A : RightAction G Q) (S : Finset G)
    (hgen : Subgroup.closure (↑S : Set G) = ⊤) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≠ 1)
    (h : testSum A S u false = testSum A S u true) : Nonempty (Duality A) := by
  classical
  let f (p : Equiv.Perm Q × Equiv.Perm Q) (a : Tests S Q) :=
    let r := testArc A S a
    intervalFactor u (A.act (p.1 r.1) r.2.2) (p.2 r.2.1)
  let b (p : Equiv.Perm Q × Equiv.Perm Q) (a : Tests S Q) :=
    let r := testArc A S a
    intervalFactor u (A.act (p.2 r.2.1) r.2.2⁻¹) (p.1 r.1)
  change (∑ p, ∏ a, f p a) = (∑ p, ∏ a, b p a) at h
  let idp := (Equiv.refl Q,Equiv.refl Q)
  have hp₀ (a : Tests S Q) : 0 < f idp a := by
    apply (factor_pos_iff h0 h1 _ _).mpr
    cases a with
    | inl r => simpa [testArc,idp,A.act_one] using r.property
    | inr r => exact le_rfl
  have hp : 0 < (∏ a : Tests S Q, f idp a) := Finset.prod_pos (fun a _ => hp₀ a)
  have hsum : 0 < ∑ p : Equiv.Perm Q × Equiv.Perm Q, ∏ a : Tests S Q, b p a := by
    rw [← h]
    exact hp.trans_le (Finset.single_le_sum
      (fun p _ => Finset.prod_nonneg (fun a _ => factor_nonneg h0 h1 _ _)) (Finset.mem_univ idp))
  have hex : ∃ p : Equiv.Perm Q × Equiv.Perm Q, (∏ a : Tests S Q, b p a) ≠ 0 := by
    by_contra H
    push_neg at H
    simp [H] at hsum
  obtain ⟨⟨σ,π⟩,hprod⟩ := hex
  have hall (a : Tests S Q) : 0 < b (σ,π) a :=
    lt_of_le_of_ne (factor_nonneg h0 h1 _ _)
      ((Finset.prod_ne_zero_iff.mp hprod a (Finset.mem_univ a)).symm)
  obtain ⟨τ,_⟩ := duality_from_two_permutations A (↑S) hgen σ π ?_ ?_
  · exact ⟨τ⟩
  · intro x y hxy
    have h := (factor_pos_iff h0 h1 _ _).mp (hall (.inl ⟨(x,y),hxy⟩))
    simpa [testArc,inv_one,A.act_one] using h
  · intro g hg x
    exact (factor_pos_iff h0 h1 _ _).mp (hall (.inr (⟨g,hg⟩,x)))

end Saf
