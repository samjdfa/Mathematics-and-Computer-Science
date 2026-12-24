import QuantumPath.UnboundedProtocol
import QuantumPath.AsymptoticMemory

namespace QuantumPath

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω]

/-- The protected bits are generated in forward order and stored in
the fair-mean recursion newest first. Sites 1 through m are the
protected inputs; site zero has the fixed supplied value. -/
def prefixInput (m : ℕ) (suffix : ℕ → Bool) (ys : List Bool) (site : ℕ) : Bool :=
  if 0 < site ∧ site≤m then ys[m-site]?.getD false else suffix site

theorem prefixInput_suffix (m : ℕ) (suffix : ℕ → Bool) (ys : List Bool)
    (site : ℕ) (outside : m < site) : prefixInput m suffix ys site=suffix site := by
  simp [prefixInput,show ¬ site≤m by omega]

theorem prefixInput_middle (m j : ℕ) (hj : j<m) (suffix : ℕ → Bool)
    (before after : List Bool) (b : Bool) (len : after.length=m-(j+1)) :
    prefixInput m suffix (after++b::before) (j+1)=b := by
  have yes : 0 < j+1 ∧ j+1≤m := by omega
  rw [prefixInput,if_pos yes,← len]
  simp [List.getElem?_append]

private theorem fairMean_integral (μ : Measure Ω) (f : Ω → List Bool → ℝ)
    (integrable : ∀ y, Integrable (fun w => f w y) μ) (j : ℕ) (history : List Bool) :
    Integrable (fun w => fairMean (f w) j history) μ ∧
      (∫ w, fairMean (f w) j history ∂μ) =
        fairMean (fun y => ∫ w, f w y ∂μ) j history := by
  induction j generalizing history with
  | zero => exact ⟨integrable _,rfl⟩
  | succ j ih =>
    obtain ⟨fInt,ef⟩ := ih (false::history)
    obtain ⟨tInt,et⟩ := ih (true::history)
    refine ⟨(fInt.add tInt).div_const 2,?_⟩
    simp only [fairMean,integral_div]
    rw [integral_add fInt tInt,ef,et]

theorem twoBranchMean_integral (μ : Measure Ω) (f : Ω → Bool → List Bool → ℝ)
    (integrable : ∀ b y, Integrable (fun w => f w b y) μ) (m j : ℕ) (history : List Bool) :
    Integrable (fun w => twoBranchMean (f w) m j history) μ ∧
      (∫ w, twoBranchMean (f w) m j history ∂μ) =
        twoBranchMean (fun b y => ∫ w, f w b y ∂μ) m j history := by
  let g (w : Ω) (p : List Bool) :=
    (fairMean (f w false) (m-(j+1)) (false::p)+fairMean (f w true) (m-(j+1)) (true::p))/2
  have dat (p : List Bool) :
      Integrable (fun w => g w p) μ ∧
        (∫ w, g w p ∂μ) =
          (fairMean (fun y => ∫ w, f w false y ∂μ) (m-(j+1)) (false::p)+
            fairMean (fun y => ∫ w, f w true y ∂μ) (m-(j+1)) (true::p))/2 := by
    obtain ⟨fInt,ef⟩ := fairMean_integral μ (fun w => f w false) (integrable false) _ _
    obtain ⟨tInt,et⟩ := fairMean_integral μ (fun w => f w true) (integrable true) _ _
    refine ⟨(fInt.add tInt).div_const 2,?_⟩
    rw [show (fun w => g w p) = fun w =>
      (fairMean (f w false) (m-(j+1)) (false::p)+
        fairMean (f w true) (m-(j+1)) (true::p))/2 from rfl,
      integral_div,integral_add fInt tInt,ef,et]
  obtain ⟨h,eq⟩ := fairMean_integral μ g (fun p => (dat p).1) j history
  exact ⟨h,by unfold twoBranchMean; rw [eq]; simp only [(dat _).2]⟩

private theorem fairMean_const' (c : ℝ) (n : ℕ) (history : List Bool) :
    fairMean (fun _ => c) n history=c := by
  induction n generalizing history with
  | zero => rfl
  | succ n ih => simp only [fairMean,ih]; ring

/-- A worst-input bound for the bit at a specified protected site
gives the averaged error used in the information theorem. Public
randomness is integrated separately for each fixed input string. -/
theorem per_input_to_fair_bound (μ : Measure Ω) (m j : ℕ) (hj : j<m)
    (f : Ω → Bool → List Bool → ℝ) (bound : ℝ)
    (integrable : ∀ b y, Integrable (fun w => f w b y) μ)
    (per_input : ∀ (y : List Bool), y.length=m →
      (∫ w, f w (y[m-(j+1)]?.getD false) y ∂μ) ≤ bound) :
    (∫ w, twoBranchMean (f w) m j [] ∂μ) ≤ bound := by
  rw [(twoBranchMean_integral μ f integrable m j []).2]
  unfold twoBranchMean
  rw [← fairMean_const' bound j []]
  apply fairMean_completion_mono
  intro prefix lp
  simp only [List.append_nil]
  have one (b : Bool) :
      fairMean (fun y => ∫ w, f w b y ∂μ) (m-(j+1)) (b::prefix) ≤ bound := by
    rw [← fairMean_const' bound (m-(j+1)) (b::prefix)]
    apply fairMean_completion_mono
    intro tail lt
    have len : (tail++b::prefix).length=m := by simp only [List.length_append,List.length_cons,lt,lp]; omega
    have idx : (tail++b::prefix)[m-(j+1)]?.getD false=b := by
      rw [← lt]
      simp [List.getElem?_append]
    simpa only [idx] using per_input (tail++b::prefix) len
  linarith [one false,one true]

theorem protected_length_eventually_valid (s : ℕ → ℕ)
    (sublinear : Tendsto (fun N => (s N : ℝ)/N) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, 0<protectedLength (s N) N ∧ protectedLength (s N) N<N := by
  have small := (protected_fraction s sublinear).eventually
    (Iio_mem_nhds (show (0 : ℝ)<1 by norm_num))
  filter_upwards [small,eventually_gt_atTop (0 : ℕ)] with N low np
  have nr : (0 : ℝ)<N := by exact_mod_cast np
  have root : 0 < Real.sqrt ((N : ℝ)*((s N : ℝ)+1)) := Real.sqrt_pos.2 (by positivity)
  have ceil : Real.sqrt ((N : ℝ)*((s N : ℝ)+1)) ≤ protectedLength (s N) N := Nat.le_ceil _
  refine ⟨by exact_mod_cast root.trans_le ceil,?_⟩
  have below := (div_lt_iff₀ nr).mp (show ((protectedLength (s N) N : ℕ) : ℝ)/N<1 from low)
  exact_mod_cast (show ((protectedLength (s N) N : ℕ) : ℝ)<N from by simpa using below)

end QuantumPath
