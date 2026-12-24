import SmoothEntropyRelease.ConcentrationBoundary
import SmoothEntropyRelease.ComparatorGates
import SmoothEntropyRelease.OracleDecision

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

/-- The first interval collapses onto its first label. All seeds of the
second interval retain their labels. -/
def collapseInterval {J M : ℕ} (o : Fin J) : Fin J ⊕ Fin M → Fin J ⊕ Fin M
  | .inl _ => .inl o
  | .inr i => .inr i

def intervalLaw {J M : ℕ} (o : Fin J) (a : ℝ) : Fin J ⊕ Fin M → ℝ
  | .inl i => if i=o then a else 0
  | .inr _ => (1-a)/M

theorem intervalLaw_probability {J M : ℕ} (o : Fin J) (hM : 0<M) {a : ℝ}
    (ha : 0≤a) (ha' : a≤1) : probability (intervalLaw (M := M) o a) := by
  have hm : (M:ℝ)≠0 := by positivity
  constructor
  · rintro (i|i)
    · by_cases h : i=o <;> simp [intervalLaw,h,ha]
    · exact div_nonneg (sub_nonneg.mpr ha') (by positivity)
  · simp [Fintype.sum_sum_type,intervalLaw,hm,Finset.sum_ite_eq',Finset.sum_ite_eq]
    <;> field_simp [hm] <;> ring

theorem intervalLaw_collision {J M : ℕ} (o : Fin J) (hM : 0<M) (a : ℝ) :
    collisionMass (intervalLaw (M := M) o a)=a^2+(1-a)^2/M := by
  have hm : (M:ℝ)≠0 := by positivity
  unfold collisionMass
  simp [Fintype.sum_sum_type,intervalLaw,ite_pow,Finset.sum_ite_eq',Finset.sum_ite_eq]
    <;> field_simp [hm] <;> ring

theorem intervalLaw_variation {J M : ℕ} (o : Fin J) (hM : 0<M) (a b : ℝ) :
    totalVariationMass (intervalLaw (M := M) o a) (intervalLaw o b)=|a-b| := by
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hl (i : Fin J) : |intervalLaw (M := M) o b (.inl i)-intervalLaw o a (.inl i)|=
      if i=o then |a-b| else 0 := by
    by_cases h : i=o <;> simp [intervalLaw,h,abs_sub_comm]
  have hr (i : Fin M) : |intervalLaw o b (.inr i)-intervalLaw o a (.inr i)|=|a-b|/M := by
    unfold intervalLaw
    rw [←sub_div,show 1-b-(1-a)=a-b by ring,abs_div,abs_of_pos hm]
  simp [totalVariationMass,Fintype.sum_sum_type,hl,hr]
    <;> field_simp [hm.ne'] <;> ring

theorem collapseInterval_law {J M : ℕ} (o : Fin J) (hM : 0<M) :
    pushLaw (collapseInterval (M := M) o) (uniformLaw _) =
      intervalLaw o ((J:ℝ)/(J+M)) := by
  have hm : (M:ℝ)≠0 := by positivity
  have hs : (J:ℝ)+M≠0 := by positivity
  funext y
  rcases y with i | i
  · by_cases he : i=o
    · subst i; simp [pushLaw,collapseInterval,Fintype.sum_sum_type,uniformLaw,uniformHeight,intervalLaw]
        <;> ring
    · simp [pushLaw,collapseInterval,Fintype.sum_sum_type,uniformLaw,intervalLaw,he,Ne.symm he]
  · simp [pushLaw,collapseInterval,Fintype.sum_sum_type,uniformLaw,uniformHeight,intervalLaw]
      <;> field_simp [hm,hs] <;> ring

def thresholdIntervals (N J M : ℕ) (hlen : 2^N=J+M) : BitStrings N ≃ Fin J ⊕ Fin M :=
  ((bigRankEquiv N).trans (finCongr hlen)).trans finSumFinEquiv.symm

def collapseSampler {N J M : ℕ} (hlen : 2^N=J+M) (o : Fin J) : BitStrings N → BitStrings N :=
  let e := thresholdIntervals N J M hlen
  fun x => e.symm (collapseInterval o (e x))

theorem collapseSampler_gate {N J M : ℕ} (hlen : 2^N=J+M) (hJ : 0<J) :
    (thresholdMaskCircuit N J).result=collapseSampler hlen (⟨0,hJ⟩ : Fin J) := by
  let e := thresholdIntervals N J M hlen
  let o : Fin J := ⟨0,hJ⟩
  have hval (x : BitStrings N) : (finSumFinEquiv (e x)).val=bigRank N x := by
    simp [e,thresholdIntervals,bigRankEquiv]
  have ho : e (fun _ => 0)=Sum.inl o := by
    apply finSumFinEquiv.injective
    apply Fin.ext
    rw [hval,bigRank_zero]
    simp [o]
  funext x
  rw [thresholdMaskCircuit_result N J (by omega)]
  change (if bigRank N x<J then _ else x)=e.symm (collapseInterval o (e x))
  apply e.injective
  rw [e.apply_symm_apply]
  cases hx : e x with
  | inl j =>
    have hv := hval x
    rw [hx] at hv
    have hj : j.val=bigRank N x := by simpa using hv
    rw [if_pos (by rw [←hj]; exact j.isLt),ho]; rfl
  | inr j =>
    have hv := hval x
    rw [hx] at hv
    have hj : J+j.val=bigRank N x := by simpa [Nat.add_comm] using hv
    rw [if_neg (by omega),hx]; rfl

theorem collapseSampler_law {N J M : ℕ} (hlen : 2^N=J+M) (o : Fin J) (hM : 0<M) :
    circuitLaw (collapseSampler hlen o)=
      intervalLaw o ((J:ℝ)/(J+M)) ∘ thresholdIntervals N J M hlen := by
  let e := thresholdIntervals N J M hlen
  have hcard := Fintype.card_congr e
  funext y
  change _=intervalLaw o ((J:ℝ)/(J+M)) (e y)
  rw [←collapseInterval_law o hM]
  unfold circuitLaw pushLaw
  apply Fintype.sum_equiv e
  intro x
  simp [collapseSampler,e,Equiv.symm_apply_eq,uniformLaw,uniformHeight,hcard]

theorem collapseSampler_witness {N J M : ℕ} (hlen : 2^N=J+M) (o : Fin J) (hM : 0<M)
    {ρ d : ℝ} (hρ : 0≤ρ) :
    let p := (J:ℝ)/(J+M)
    1/2+d≤p → 0≤p-ρ → p-ρ≤1 → (p-ρ)^2+(1-(p-ρ))^2/M≤1/4 →
      (∃ y, 1/2+d≤circuitLaw (collapseSampler hlen o) y) ∧
      collisionPromiseHigh (circuitLaw (collapseSampler hlen o)) ρ (1/2) := by
  intro p hlow ha hb hcoll
  let e := thresholdIntervals N J M hlen
  let y := e.symm (.inl o)
  let q := intervalLaw (M := M) o (p-ρ)
  have hq := intervalLaw_probability o hM ha hb
  have hs (f : (Fin J ⊕ Fin M) → ℝ) : (∑ x, f (e x))=∑ i, f i :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [collapseSampler_law hlen o hM]
  refine ⟨⟨y,by simpa [y,e,intervalLaw,p] using hlow⟩,q ∘ e,⟨fun x => hq.1 (e x),?_⟩,?_,?_⟩
  · exact (hs q).trans hq.2
  · change (∑ x, |q (e x)-intervalLaw o p (e x)|)/2≤ρ
    rw [hs (fun i => |q i-intervalLaw o p i|)]
    change totalVariationMass (intervalLaw o p) q≤ρ
    rw [intervalLaw_variation o hM p (p-ρ),show p-(p-ρ)=ρ by ring,abs_of_nonneg hρ]
  · change (∑ x, q (e x)^2)≤(1/2:ℝ)/2
    rw [hs (fun i => q i^2)]
    change collisionMass (intervalLaw (M := M) o (p-ρ))≤(1/2:ℝ)/2
    rw [intervalLaw_collision o hM]
    convert hcoll using 1 <;> norm_num

theorem near_half_overlap_circuit {N : ℕ} (hN : 16≤N) {d : ℝ} (hd : 0≤d)
    (hmargin : d≤inverseSquare N-16/(2:ℝ)^N) :
    ∃ C : GateSampler N N, C.gates.length≤4*N+1 ∧ (∃ y, 1/2+d≤circuitLaw C.result y) ∧
      collisionPromiseHigh (circuitLaw C.result) (inverseSquare N) (1/2) := by
  let S := 2^N
  let ρ := inverseSquare N
  let J := ⌈(1/2+d)*(S:ℝ)⌉₊
  have hS : 0<S := pow_pos (by decide) _
  have hSr : (0:ℝ)<S := by exact_mod_cast hS
  have hρ : 0≤ρ := by dsimp [ρ,inverseSquare]; positivity
  have hρ' : ρ≤1/4 := by
    have h : (2:ℝ)≤N := by exact_mod_cast (show 2≤N by omega)
    dsimp [ρ,inverseSquare]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hJlo := Nat.le_ceil ((1/2+d)*(S:ℝ))
  have hJhi := Nat.ceil_lt_add_one (show 0≤(1/2+d)*(S:ℝ) by positivity)
  change (1/2+d)*(S:ℝ)≤(J:ℝ) at hJlo
  change (J:ℝ)<(1/2+d)*(S:ℝ)+1 at hJhi
  have hJp : 0<J := by exact_mod_cast (show (0:ℝ)<J from
    (mul_pos (by linarith : 0<1/2+d) hSr).trans_le hJlo)
  have hm : d≤ρ-16/(S:ℝ) := by simpa [S,ρ] using hmargin
  have hp₁ : 1/2+d≤(J:ℝ)/S := (le_div_iff₀ hSr).mpr hJlo
  have hp₂ : (J:ℝ)/S≤1/2+d+1/(S:ℝ) := by
    apply (div_le_iff₀ hSr).mpr
    calc
      (J:ℝ) ≤ (1/2+d)*(S:ℝ)+1 := hJhi.le
      _ = (1/2+d+1/(S:ℝ))*(S:ℝ) := by field_simp [hSr.ne']; ring
  have hp₃ : (J:ℝ)/S≤3/4 := by
    have hpos : 0≤1/(S:ℝ) := by positivity
    have he : 16/(S:ℝ)=16*(1/(S:ℝ)) := by ring
    linarith only [hp₂,hρ',hm,hpos,he]
  have hJS : J<S := by
    have hx := (div_le_iff₀ hSr).mp hp₃
    exact_mod_cast (show (J:ℝ)<S by linarith)
  let M := S-J
  have hM : 0<M := Nat.sub_pos_of_lt hJS
  have hlen : 2^N=J+M := by change S=J+(S-J); omega
  have he : (J:ℝ)+M=S := by exact_mod_cast (show J+M=S by omega)
  have hcount : (S:ℝ)/4≤M := by have h := (div_le_iff₀ hSr).mp hp₃; linarith
  obtain ⟨ha,_,_,hc⟩ := concentration_margin_witness_arithmetic hS hM hcount hρ
    (by linarith : ρ≤1/2) hd hm hp₁ hp₂
  let o : Fin J := ⟨0,hJp⟩
  refine ⟨thresholdMaskCircuit N J,thresholdMaskCircuit_size _ _,?_⟩
  rw [collapseSampler_gate hlen hJp]
  apply collapseSampler_witness hlen o hM hρ
  all_goals rw [he]
  · exact hp₁
  · exact ha
  · linarith only [hp₃,hρ]
  · exact hc.le

theorem near_half_overlap_sampler {N : ℕ} (hN : 16≤N) {d : ℝ} (hd : 0≤d)
    (hmargin : d≤inverseSquare N-16/(2:ℝ)^N) :
    ∃ C : BitStrings N → BitStrings N, (∃ y, 1/2+d≤circuitLaw C y) ∧
      collisionPromiseHigh (circuitLaw C) (inverseSquare N) (1/2) := by
  obtain ⟨C,_,h⟩ := near_half_overlap_circuit hN hd hmargin
  exact ⟨C.result,h⟩

theorem half_interval_capacity (N : ℕ) (h : 8≤N) : N^2≤2^(N-1) := by
  induction N, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-1=(n-1)+1 by omega,pow_succ]
    have hx : (n+1)^2≤n^2*2 := by
      have hmul := Nat.mul_le_mul_left n (show 3≤n by omega)
      nlinarith
    exact hx.trans (Nat.mul_le_mul_right _ ih)

theorem half_leakage_overlap_circuit {N : ℕ} (hN : 8≤N) :
    ∃ C : GateSampler N N, C.gates.length≤4*N+1 ∧ (∃ y, 1/2≤circuitLaw C.result y) ∧
      collisionPromiseHigh (circuitLaw C.result) (inverseSquare N) (1/2) := by
  let M := 2^(N-1)
  have hM : 0<M := pow_pos (by decide) _
  let o : Fin M := ⟨0,hM⟩
  have hlen : 2^N=M+M := by
    calc
      2^N = 2^((N-1)+1) := by congr 1; omega
      _ = M+M := by rw [pow_succ]; change M*2=M+M; omega
  let ρ := inverseSquare N
  have hp : (M:ℝ)/(M+M)=1/2 := by field_simp [(by positivity : (M:ℝ)≠0)] <;> ring
  have hNr : (2:ℝ)≤N := by exact_mod_cast (show 2≤N by omega)
  have hρ : 0≤ρ := by dsimp [ρ,inverseSquare]; positivity
  have hρ' : ρ≤1/4 := by
    dsimp [ρ,inverseSquare]; rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hr : 1/(M:ℝ)≤ρ := by
    dsimp [ρ,inverseSquare]; rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast half_interval_capacity N hN
  have hc : (1/2-ρ)^2+(1-(1/2-ρ))^2/(M:ℝ)≤1/4 := by
    have hv := pow_le_pow_left₀ (by linarith : 0≤1-(1/2-ρ))
      (by linarith : 1-(1/2-ρ)≤3/4) 2
    have ha := mul_le_mul_of_nonneg_left hr (sq_nonneg (1-(1/2-ρ)))
    have hb := mul_le_mul_of_nonneg_right hv hρ
    have hs := mul_le_mul_of_nonneg_left hρ' hρ
    rw [div_eq_mul_one_div]
    nlinarith only [ha,hb,hs,hρ]
  refine ⟨thresholdMaskCircuit N M,thresholdMaskCircuit_size _ _,?_⟩
  rw [collapseSampler_gate hlen hM]
  have hw := collapseSampler_witness (d := 0) hlen o hM hρ
  rw [hp] at hw
  simpa only [add_zero] using hw (by norm_num) (by linarith) (by linarith) hc

theorem half_leakage_overlap_sampler {N : ℕ} (hN : 8≤N) :
    ∃ C : BitStrings N → BitStrings N, (∃ y, 1/2≤circuitLaw C y) ∧
      collisionPromiseHigh (circuitLaw C) (inverseSquare N) (1/2) := by
  obtain ⟨C,_,h⟩ := half_leakage_overlap_circuit hN
  exact ⟨C.result,h⟩

end
end SmoothEntropyRelease
