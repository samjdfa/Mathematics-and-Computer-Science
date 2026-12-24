import QuantumPath.PathwiseTime

namespace QuantumPath

open Filter Set
open scoped Topology

/-- A pathwise cap is an admissible bound on the worst mean.
Lower bounds on each achievable mean therefore pass to the
infimum of either family of achievable costs. -/
theorem achievable_infima (caps means : Set ℝ) (included : caps⊆means)
    (cap : caps.Nonempty) (positive : ∀ t∈means, 0≤t) (lower : ℝ)
    (each : ∀ t∈means, lower≤t) (upper : ℝ) (feasible : upper∈caps) :
    lower≤sInf means ∧ sInf means≤sInf caps ∧ sInf caps≤upper := by
  have meanNE : means.Nonempty := ⟨upper,included feasible⟩
  have meanBB : BddBelow means := ⟨0,positive⟩
  have capBB : BddBelow caps := ⟨0,fun t ht => positive t (included ht)⟩
  exact ⟨le_csInf meanNE each,le_csInf cap (fun t ht => csInf_le meanBB (included ht)),
    csInf_le capBB feasible⟩

theorem asymptotic_infimum_order (a δ : ℝ) (a0 : 0<a) (δ1 : δ<1/2)
    (s : ℕ → ℕ) (small : Tendsto (fun N => (s N : ℝ)/N) atTop (𝓝 0))
    (caps means : ℕ → Set ℝ)
    (included : ∀ N, caps N⊆means N)
    (positive : ∀ N t, t∈means N → 0≤t)
    (bound : ∀ N m : ℕ, ∀ mp : 0<m, m<N → ∀ t∈means N,
      2*((N : ℝ)-m)/a*max 0 (beta (s N) m (by positivity) (by exact_mod_cast mp)-δ)≤t)
    (upper : ℝ) (feasible : ∀ N>0, upper*(N : ℝ)/a∈caps N) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop,
      c*(N : ℝ)/a≤sInf (means N) ∧
      sInf (means N)≤sInf (caps N) ∧
      sInf (caps N)≤upper*(N : ℝ)/a := by
  let c := (1-2*δ)/2
  have cp : 0<c := by unfold c; linarith
  refine ⟨c,cp,?_⟩
  let m (N : ℕ) := protectedLength (s N) N
  let mm (N : ℕ) := max 1 (m N)
  have mp (N : ℕ) : (0 : ℝ)<mm N := by exact_mod_cast (zero_lt_one.trans_le (le_max_left _ _))
  let ℓ (N : ℕ) := 2*((N : ℝ)-mm N)/a*max 0 (beta (s N) (mm N) (by positivity) (mp N)-δ)
  have valid : ∀ᶠ N in atTop, 0<m N ∧ m N<N :=
    protected_length_eventually_valid s small
  have raw : ∀ᶠ N in atTop, ∃ mpos : (0 : ℝ)<protectedLength (s N) N,
      2*((N : ℝ)-protectedLength (s N) N)/a *
        max 0 (beta (s N) (protectedLength (s N) N) (by positivity) mpos-δ)≤ℓ N := by
    filter_upwards [valid] with N h
    have eq : mm N=m N := max_eq_right (Nat.succ_le_of_lt h.1)
    refine ⟨by exact_mod_cast h.1,?_⟩
    simpa only [ℓ,eq,m]
  have uniform := asymptotic_time_lower a δ a0 δ1.le s small ℓ raw c cp
  filter_upwards [uniform,valid,eventually_gt_atTop (0 : ℕ)] with N h hN Np
  have same : mm N=m N := max_eq_right (Nat.succ_le_of_lt hN.1)
  have every (t : ℝ) (ht : t∈means N) : ℓ N≤t := by
    simpa only [ℓ,same,m] using bound N (m N) hN.1 hN.2 t ht
  have lower : c*(N : ℝ)/a≤ℓ N := by
    convert h using 1
    unfold c
    ring
  have value := feasible N Np
  exact achievable_infima (caps N) (means N) (included N) ⟨_,value⟩ (positive N) _
    (fun t ht => lower.trans (every t ht)) _ value

theorem feedback_cap_constant (δ a : ℝ) (δ0 : 0<δ) (δ1 : δ<1/2) (a0 : 0<a)
    (N : ℕ) (Np : 0<N) (target start : Site N) (L : ℕ) (addr : N≤2^L) :
    ∃ T : PathQuery N Unit,
      T.TimeCap a (((failureBits δ+1 : ℕ) : ℝ)*((2 : ℝ)^31+16)/64 * N/a) ∧
      ∀ bits : ℕ → Bool,
        1-(((T.toQueryTree start).execute bits).probability (bits target.val)
          PathQuery.unitSummary.state).re≤δ := by
  obtain ⟨T,cap,correct⟩ := PathQuery.no_summary_cap N Np target start a δ a0 δ0 δ1 L addr
  refine ⟨T,?_ ,correct⟩
  convert cap using 1
  push_cast
  field_simp [ne_of_gt a0] <;> ring

end QuantumPath
