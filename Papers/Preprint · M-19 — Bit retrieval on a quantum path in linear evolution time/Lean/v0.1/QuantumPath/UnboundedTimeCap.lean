import QuantumPath.FiniteOptimum
import QuantumPath.ObservedPreparation

namespace QuantumPath.QueryInstruction

open Filter
open scoped Topology

variable {C H : Type} [Fintype H] [DecidableEq H] {N : ℕ}
variable (instr : C → QueryInstruction C H N)

/-- Every finite prefix must respect the same elapsed evolution
budget. Taking the supremum of prefix costs gives the mean for
the unrestricted controller. -/
def BoundedEvolution (a : ℝ) (control : C) (B : ℝ) : Prop :=
  ∀ n, (instr.truncate false n control).TimeCap a B

noncomputable def meanEvolution (a : ℝ) (bits : ℕ → Bool) (control : C)
    (x : Site N) (ρ : Matrix H H ℂ) : ℝ :=
  ⨆ n, (instr.truncate false n control).expectedTime a bits x ρ

theorem boundedEvolution_implies_mean (a B : ℝ) (bits : ℕ → Bool) (control : C)
    (x : Site N) (ρ : Matrix H H ℂ) (pos : QueryTree.Positive ρ)
    (cap : instr.BoundedEvolution a control B) :
    instr.meanEvolution a bits control x ρ≤B*ρ.trace.re := by
  unfold meanEvolution
  exact ciSup_le fun n => PathQuery.timeCap_expected a bits (instr.truncate false n control)
    B (cap n) x ρ pos

theorem prefix_evolution_tends (a : ℝ) (a0 : 0<a) (bits : ℕ → Bool) (control : C)
    (x : Site N) (ρ : Matrix H H ℂ) (pos : QueryTree.Positive ρ)
    (bound : BddAbove (Set.range fun n => (instr.truncate false n control).expectedTime a bits x ρ)) :
    Tendsto (fun n => (instr.truncate false n control).expectedTime a bits x ρ)
      atTop (𝓝 (instr.meanEvolution a bits control x ρ)) :=
  tendsto_atTop_ciSup (truncate_time_mono instr false a a0 bits control x ρ pos) bound

theorem observed_hit_cap_bound (a : ℝ) (a0 : 0<a) (bits : ℕ → Bool)
    (control : C) (target origin : Site N) (ne : target≠origin)
    (ρ : Matrix H H ℂ) (pos : QueryTree.Positive ρ) (norm : ρ.trace=1) (B : ℝ)
    (cap : instr.BoundedEvolution a control B) :
    instr.eventualHit (fun j => decide (j=target)) bits control origin ρ *
      displacement target.val origin.val/a≤B := by
  apply unbounded_observed_preparation instr target origin ne bits a a0 control ρ pos
    (instr.eventualHit (fun j => decide (j=target)) bits control origin ρ) B le_rfl
  intro n
  have h := PathQuery.timeCap_expected a bits (instr.truncate false n control)
    B (cap n) origin ρ pos
  rwa [norm,Complex.one_re,mul_one] at h

end QuantumPath.QueryInstruction
