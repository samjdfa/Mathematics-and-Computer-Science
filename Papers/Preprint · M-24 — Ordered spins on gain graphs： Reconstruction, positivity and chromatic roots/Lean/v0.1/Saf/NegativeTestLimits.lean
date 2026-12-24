import Saf.IdentityTransfers

open scoped BigOperators Topology
open Filter

namespace Saf

variable {Q G I : Type*} [Fintype Q] [Nonempty Q] [Fintype I] [Group G] [PartialOrder Q]

noncomputable def attenuatedCenter (a : ℝ) (f : Q → ℝ) (x : Q) : ℝ :=
  centerMean f x+a*uniformMean f

theorem uniformMean_tendsto (f : ℕ → Q → ℝ) (g : Q → ℝ)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => uniformMean (f n)) atTop (𝓝 (uniformMean g)) := by
  exact (tendsto_finset_sum Finset.univ (fun x _ => h x)).div_const _

theorem uniformMean_affine (a b : ℝ) (f : Q → ℝ) :
    uniformMean (fun x => a*f x+b)=a*uniformMean f+b := by
  have hq : (Fintype.card Q:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold uniformMean
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem mean_attenuatedCenter (a : ℝ) (f : Q → ℝ) :
    uniformMean (attenuatedCenter a f)=a*uniformMean f := by
  have h : attenuatedCenter a f=(fun x => 1*f x+(a-1)*uniformMean f) := by
    funext x
    unfold attenuatedCenter centerMean
    ring
  rw [h,uniformMean_affine]
  ring

theorem attenuatedCenter_comp (a b : ℝ) (f : Q → ℝ) :
    attenuatedCenter a (attenuatedCenter b f)=attenuatedCenter (a*b) f := by
  funext x
  unfold attenuatedCenter centerMean
  rw [show uniformMean (fun y => f y-uniformMean f+b*uniformMean f)=b*uniformMean f from
    mean_attenuatedCenter b f]
  ring

theorem attenuatedCenter_one (f : Q → ℝ) : attenuatedCenter 1 f=f := by
  funext x
  unfold attenuatedCenter centerMean
  ring

/-- Exact normalized chain operator after any finite number of
blocks, including an empty chain. -/
theorem attenuatedCenter_iterate (a : ℝ) (n : ℕ) (f : Q → ℝ) :
    (attenuatedCenter a)^[n] f=attenuatedCenter (a^n) f := by
  induction n generalizing f with
  | zero => exact (attenuatedCenter_one f).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,attenuatedCenter_comp,pow_succ']

theorem attenuatedCenter_C (z : ℝ) (f : Q → ℝ) (x : Q) :
    f x-z*uniformMean f=attenuatedCenter (1-z) f x := by
  unfold attenuatedCenter centerMean
  ring

theorem attenuatedCenter_F (z : ℝ) (f : Q → ℝ) (x : Q) :
    (3*f x-2*z*uniformMean f)/3=attenuatedCenter (1-2*z/3) f x := by
  unfold attenuatedCenter centerMean
  ring

theorem attenuatedCenter_limit {a : ℝ} (ha : 0≤a) (ha' : a<1)
    (f : ℕ → Q → ℝ) (g : Q → ℝ) (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (x : Q) :
    Tendsto (fun n => attenuatedCenter (a^n) (f n) x) atTop (𝓝 (centerMean g x)) := by
  have hMean := uniformMean_tendsto f g h
  have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one ha ha'
  simpa [attenuatedCenter,centerMean] using ((h x).sub hMean).add (hPow.mul hMean)

theorem repeated_mark_limit [DecidableEq G] (A : RightAction G Q) (S : Finset G)
    (α : ℝ) (hα : 1<α) (x : Q) :
    Tendsto (fun n => repeatedSquareMark A S α n x) atTop
      (𝓝 (if x∈movedFor A (↑S : Set G) then 1 else 0)) := by
  classical
  let a (g : G) := 1-(if A.act x g=x then (1:ℝ) else 0)/α
  let b (g : G) : ℝ := if A.act x g=x then 0 else 1
  have h (g : G) : Tendsto (fun n => a g^n) atTop (𝓝 (b g)) := by
    by_cases hg : A.act x g=x
    · have hα₀ : 0<α := by linarith
      have hp : 0<(1:ℝ)/α := by positivity
      have hq : (1:ℝ)/α≤1 := (div_le_one hα₀).mpr hα.le
      simpa [a,b,hg] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤1-1/α by linarith) (show 1-1/α<1 by linarith)
    · simpa [a,b,hg] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  have hP := tendsto_finset_prod S (fun g _ => h g)
  have hEq : (∏ g∈S,b g)=(if x∈movedFor A (↑S : Set G) then 1 else 0) := by
    by_cases hM : x∈movedFor A (↑S : Set G)
    · rw [if_pos hM]
      exact Finset.prod_eq_one (fun g hg => if_neg (hM g hg))
    · rw [if_neg hM]
      obtain ⟨g,hg,he⟩ : ∃ g∈S, A.act x g=x := by
        by_contra hn
        push_neg at hn
        exact hM hn
      exact Finset.prod_eq_zero hg (if_pos he)
  rw [← hEq]
  exact hP

/-- Spelling out the finite normalized network calculation
keeps the length of the chains and the number of marks finite. -/
noncomputable def finiteArm (a : ℝ) (markW markA : ℕ → Q → ℝ) (n : ℕ) : ℕ → Q → ℝ
  | 0 => attenuatedCenter (a^n) (markA n)
  | t+1 => attenuatedCenter (a^n) (fun x => markW n x*finiteArm a markW markA n t x)

theorem finiteArm_limit (a : ℝ) (ha : 0≤a) (ha' : a<1) (W A : Finset Q)
    (markW markA : ℕ → Q → ℝ)
    (hW : ∀ x, Tendsto (fun n => markW n x) atTop (𝓝 (spinIndicator W x)))
    (hA : ∀ x, Tendsto (fun n => markA n x) atTop (𝓝 (spinIndicator A x))) :
    ∀ t x, Tendsto (fun n => finiteArm a markW markA n t x) atTop (𝓝 (centeredArm W A t x)) := by
  intro t
  induction t with
  | zero => exact fun x => attenuatedCenter_limit ha ha' markA _ hA x
  | succ t ih =>
    intro x
    apply attenuatedCenter_limit ha ha'
    intro y
    have h := (hW y).mul (ih y)
    have he : spinIndicator W y * centeredArm W A t y=restrictSpins W (centeredArm W A t) y := by
      classical
      by_cases hy : y∈W <;> simp [spinIndicator,restrictSpins,hy]
    simpa [he] using h

theorem centeredArms_limit (W : Finset Q) (A : I → Finset Q)
    (hW : W.Nonempty) (hA : ∀ i, A i⊆W) :
    Tendsto (fun t : ℕ => uniformMean (restrictSpins W (fun x => ∏ i, centeredArm W (A i) t x))) atTop
      (𝓝 (uniformMean (restrictSpins W (fun x =>
        ∏ i, (spinIndicator (A i) x-spinMass (A i)/spinMass W))))) := by
  classical
  have hn : (Fintype.card Q:ℝ)>0 := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hp : 0<spinMass W := by
    unfold spinMass
    exact div_pos (by exact_mod_cast Finset.card_pos.mpr hW) hn
  have hp' : spinMass W≤1 := (div_le_one hn).mpr (by exact_mod_cast Finset.card_le_univ W)
  have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤1-spinMass W by linarith)
    (show 1-spinMass W<1 by linarith)
  apply uniformMean_tendsto
  intro x
  by_cases hx : x∈W
  · simp only [restrictSpins,if_pos hx]
    apply tendsto_finset_prod
    intro i _
    let q := spinMass (A i)/spinMass W
    have hTail : Tendsto (fun t : ℕ => (1-spinMass W)^(t+1)) atTop (𝓝 (0:ℝ)) := by
      simpa [pow_succ] using hPow.mul_const (1-spinMass W)
    have hi := tendsto_const_nhds.add (hTail.const_mul q)
    simpa [centeredArm_on_mark W (A i) (hA i) hW _ _ hx,q] using hi
  · simpa [restrictSpins,hx] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

theorem finite_test_negative (a : ℝ) (ha : 0≤a) (ha' : a<1) (W : Finset Q)
    (A : I → Finset Q) (hW : W.Nonempty) (hA : ∀ i, A i⊆W)
    (markW : ℕ → Q → ℝ) (markA : I → ℕ → Q → ℝ)
    (hMW : ∀ x, Tendsto (fun n => markW n x) atTop (𝓝 (spinIndicator W x)))
    (hMA : ∀ i x, Tendsto (fun n => markA i n x) atTop (𝓝 (spinIndicator (A i) x)))
    (hNeg : uniformMean (restrictSpins W (fun x =>
      ∏ i, (spinIndicator (A i) x-spinMass (A i)/spinMass W)))<0) :
    ∃ t n : ℕ, uniformMean (fun x => markW n x*
      ∏ i, finiteArm a markW (markA i) n t x)<0 := by
  have hFirst := centeredArms_limit W A hW hA
  have hEvent := hFirst (Iio_mem_nhds hNeg)
  obtain ⟨t,ht⟩ := hEvent.exists
  have hFinite : Tendsto (fun n => uniformMean (fun x => markW n x*
      ∏ i, finiteArm a markW (markA i) n t x)) atTop
      (𝓝 (uniformMean (restrictSpins W (fun x => ∏ i, centeredArm W (A i) t x)))) := by
    apply uniformMean_tendsto
    intro x
    have hP := tendsto_finset_prod Finset.univ
      (fun i _ => finiteArm_limit a ha ha' W (A i) markW (markA i) hMW (hMA i) t x)
    have h := (hMW x).mul hP
    have he : spinIndicator W x*(∏ i, centeredArm W (A i) t x)=
        restrictSpins W (fun x => ∏ i, centeredArm W (A i) t x) x := by
      classical
      by_cases hx : x∈W <;> simp [spinIndicator,restrictSpins,hx]
    simpa [he] using h
  obtain ⟨n,hn⟩ := (hFinite (Iio_mem_nhds ht)).exists
  exact ⟨t,n,hn⟩

end Saf
