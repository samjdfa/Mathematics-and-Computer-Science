import QuantumPath.RegularizedHolevo

namespace QuantumPath

open Set
open scoped BigOperators

theorem fairMean_mono (f g : List Bool → ℝ) (le : ∀ y, f y ≤ g y) (n : ℕ) (h : List Bool) :
    fairMean f n h ≤ fairMean g n h := by
  induction n generalizing h with
  | zero => exact le h
  | succ n ih => exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem fairMean_one_sub (f : List Bool → ℝ) (n : ℕ) (h : List Bool) :
    fairMean (fun y => 1-f y) n h = 1-fairMean f n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [fairMean, ih]; ring

theorem fairMean_domain (e : List Bool → ℝ) (bounds : ∀ y, e y ∈ Icc 0 1)
    (n : ℕ) (h : List Bool) : fairMean e n h ∈ Icc 0 1 := by
  induction n generalizing h with
  | zero => exact bounds h
  | succ n ih =>
    obtain ⟨l, l'⟩ := ih (false::h)
    obtain ⟨r, r'⟩ := ih (true::h)
    exact ⟨by simp only [fairMean]; linarith, by simp only [fairMean]; linarith⟩

theorem fairMean_entropy (e : List Bool → ℝ) (bounds : ∀ y, e y ∈ Icc 0 1)
    (n : ℕ) (h : List Bool) :
    fairMean (fun y => binaryEntropy (e y)) n h ≤ binaryEntropy (fairMean e n h) := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    let select : Bool → ℝ := fun bit => fairMean e n (bit::h)
    have step := binaryEntropy_weighted (fun _ : Bool => 1/2) select (by intro; norm_num)
      (by rw [Fintype.sum_bool]; norm_num) (fun i => fairMean_domain e bounds n (i::h))
    rw [Fintype.sum_bool, Fintype.sum_bool] at step
    have left : (1/2 : ℝ)*binaryEntropy (select false)+(1/2 : ℝ)*binaryEntropy (select true) =
        (binaryEntropy (select false)+binaryEntropy (select true))/2 := by ring
    have right : (1/2 : ℝ)*select false+(1/2 : ℝ)*select true =
        (select false+select true)/2 := by ring
    rw [left, right] at step
    exact (div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)).trans step

noncomputable def levelGap {Q : Type} (mix : Q → Q → Q) (entropy : Q → ℝ)
    (leaf : List Bool → Q) (m j : ℕ) (h : List Bool) : ℝ :=
  fairMean (fun y => nodeGap mix entropy (averageState mix leaf (m-(j+1)) (false::y))
      (averageState mix leaf (m-(j+1)) (true::y))) j h

theorem gapTotal_levels {Q : Type} (mix : Q → Q → Q) (entropy : Q → ℝ)
    (leaf : List Bool → Q) (m : ℕ) (h : List Bool) :
    gapTotal mix entropy leaf m h = ∑ j ∈ Finset.range m, levelGap mix entropy leaf m j h := by
  induction m generalizing h with
  | zero => simp [gapTotal]
  | succ m ih =>
    rw [Finset.sum_range_succ', gapTotal, ih (false::h), ih (true::h)]
    have root : levelGap mix entropy leaf (m+1) 0 h =
        nodeGap mix entropy (averageState mix leaf m (false::h))
          (averageState mix leaf m (true::h)) := by simp [levelGap, fairMean]
    have later (j : ℕ) : levelGap mix entropy leaf (m+1) (j+1) h =
        (levelGap mix entropy leaf m j (false::h) + levelGap mix entropy leaf m j (true::h))/2 := by
      unfold levelGap
      simp only [fairMean, show m+1-(j+1+1) = m-(j+1) by omega]
    simp only [later, root, Finset.sum_div, Finset.sum_add_distrib]
    ring

/-- The average rather than the maximum conditional error at each
query depth enters the fair-prefix information inequality. -/
theorem protected_prefix_entropy {Q : Type} (mix : Q → Q → Q) (entropy : Q → ℝ)
    (leaf : List Bool → Q) (m : ℕ) (h : List Bool) (errors : ℕ → List Bool → ℝ)
    (bounds : ∀ j y, errors j y ∈ Icc 0 1) (ε : ℝ) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1/2)
    (average : ∀ j < m, fairMean (errors j) j h ≤ ε)
    (localDecode : ∀ j < m, ∀ y,
      1-binaryEntropy (errors j y) ≤
        nodeGap mix entropy (averageState mix leaf (m-(j+1)) (false::y))
          (averageState mix leaf (m-(j+1)) (true::y)))
    (s : ℝ) (nonnegative : ∀ y, 0 ≤ entropy (leaf y))
    (memory : entropy (averageState mix leaf m h) ≤ s) :
    (m : ℝ)*(1-binaryEntropy ε) ≤ s := by
  have perLevel (j : ℕ) (hj : j < m) : 1-binaryEntropy ε ≤ levelGap mix entropy leaf m j h := by
    have dom := fairMean_domain (errors j) (bounds j) j h
    have good := average j hj
    have mono := binaryEntropy_strictMono.monotoneOn
      ⟨dom.1, good.trans ε1⟩ ⟨ε0,ε1⟩ good
    have Jensen := fairMean_entropy (errors j) (bounds j) j h
    calc
      _ ≤ 1-fairMean (fun y => binaryEntropy (errors j y)) j h := by linarith
      _ = fairMean (fun y => 1-binaryEntropy (errors j y)) j h := (fairMean_one_sub _ _ _).symm
      _ ≤ _ := fairMean_mono _ _ (localDecode j hj) j h
  have sum := Finset.sum_le_sum (s := Finset.range m) (fun j hj => perLevel j (Finset.mem_range.mp hj))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← gapTotal_levels,
    ← holevo_tree_chain] at sum
  exact sum.trans (holevo_tree_upper mix entropy leaf m h s nonnegative memory)

/-- The threshold consequence of a censored decoder whose actual
mean exposure and retrieval error give the unconditional error bound. -/
theorem censored_prefix_tradeoff {Q : Type} (mix : Q → Q → Q) (entropy : Q → ℝ)
    (leaf : List Bool → Q) (m : ℕ) (h : List Bool) (errors : ℕ → List Bool → ℝ)
    (bounds : ∀ j y, errors j y ∈ Icc 0 1) (s δ a r T : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hm : 0 < m) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (average : ∀ j < m, fairMean (errors j) j h ≤ δ+(a*T/r)/2)
    (localDecode : ∀ j < m, ∀ y,
      1-binaryEntropy (errors j y) ≤
        nodeGap mix entropy (averageState mix leaf (m-(j+1)) (false::y))
          (averageState mix leaf (m-(j+1)) (true::y)))
    (nonnegative : ∀ y, 0 ≤ entropy (leaf y))
    (memory : entropy (averageState mix leaf m h) ≤ s) :
    let hmR : (0 : ℝ) < m := by exact_mod_cast hm
    2*r/a * max 0 (beta s m hs hmR - δ) ≤ T := by
  dsimp only
  apply threshold_tradeoff ha hr (by exact_mod_cast hm) hs hδ hT
  intro below
  exact protected_prefix_entropy mix entropy leaf m h errors bounds _ (by positivity)
    below.le average localDecode s nonnegative memory

end QuantumPath
