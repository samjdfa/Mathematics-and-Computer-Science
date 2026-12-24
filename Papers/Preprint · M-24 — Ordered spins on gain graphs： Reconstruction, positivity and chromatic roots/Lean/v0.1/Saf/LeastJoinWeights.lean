import Saf.LeastComponentJoins
import Saf.ForestComponentWeights

open scoped BigOperators

namespace Saf

variable {V E G Q : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype E] [LinearOrder E] [Group G] [Fintype G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

def joinComponent (D : GainDigraph V E G) (J : Finset E) (f : E) :
    Components D (↑J) → Components D (↑(insert f J)) :=
  Quotient.map id (fun _ _ h => component_mono D (fun _ e => Finset.mem_insert_of_mem e) h)

theorem joinComponent_surjective (D : GainDigraph V E G) (J : Finset E) (f : E) :
    Function.Surjective (joinComponent D J f) := by
  intro c
  induction c using Quotient.inductionOn with
  | _ v => exact ⟨componentVertex D J v,rfl⟩

theorem joinComponent_eq_iff (D : GainDigraph V E G) (J : Finset E) (f : E)
    (hf : LeastJoin D J f) (a b : Components D (↑J)) :
    joinComponent D J f a=joinComponent D J f b ↔ a=b ∨
    (a=componentVertex D J (D.tail f) ∧ b=componentVertex D J (D.head f)) ∨
    (a=componentVertex D J (D.head f) ∧ b=componentVertex D J (D.tail f)) := by
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      have h := join_bridge_component_iff D J f (fun h => hf.1 (Quotient.sound h)) x y
      exact Quotient.eq.trans (h.trans (by rw [Quotient.eq,Quotient.eq,Quotient.eq,Quotient.eq,Quotient.eq];
        tauto))

/-- Put a single potential on the larger forest and use its
restriction for the smaller one. Each active gain is then
identical on both sides of the bridge insertion. -/
theorem leastJoin_weight (A : RightAction G Q) (D : GainDigraph V E G) (J : Finset E)
    (hAnti : ∀ x y : Q, x≤y → x=y) (hJ : SpanningForest D J)
    (f : E) (hf : LeastJoin D J f) :
    ((kernelSpins A).card:ℝ)/Fintype.card Q*forestWeight A D J ≤
      forestWeight A D (insert f J) := by
  classical
  let H := insert f J
  let a := componentVertex D J (D.tail f)
  let b := componentVertex D J (D.head f)
  let m := joinComponent D J f
  let k := m a
  have hab : a≠b := hf.1
  have hbk : m b=k := (joinComponent_eq_iff D J f hf b a).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))
  obtain ⟨p,hp⟩ := forest_potential D H (leastJoin_forest D J hJ f hf).2
  have hpJ : ∀ e∈J, p (D.tail e)*D.gain e=p (D.head e) :=
    fun e he => hp e (Finset.mem_insert_of_mem he)
  let w := componentWeight A D J p
  let v := componentWeight A D H p
  have hw (c) : 0≤w c ∧ w c≤1 := componentWeight_bounds A D J p c
  have hv (c) : 0≤v c := (componentWeight_bounds A D H p c).1
  rw [forestWeight_product A D J hAnti p hpJ,forestWeight_product A D H hAnti p hp]
  change _*(∏ c, w c)≤∏ c, v c
  by_cases h0 : ∏ c, w c=0
  · rw [h0,mul_zero]
    exact Finset.prod_nonneg (fun c _ => hv c)
  have hpass (c) : (componentPass A D J p c).Nonempty := by
    by_contra hn
    have hEmpty : componentPass A D J p c=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hc : w c=0 := by simp [w,componentWeight,hEmpty]
    exact (Finset.prod_ne_zero_iff.mp h0 c (Finset.mem_univ _)) hc
  have hActive := leastJoin_no_new_activity D J f hf
  have hAll : kernelSpins A⊆componentPass A D H p k := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun e he _ hFix => ?_⟩
    have heJ : e∈externalActivity D J := hActive ▸ he
    have hxJ := kernelSpins_subset_pass_of_positive A D J p _ (hpass (componentVertex D J (D.tail e))) hx
    exact (Finset.mem_filter.mp hxJ).2 e heJ rfl hFix
  have hMass : ((kernelSpins A).card:ℝ)/Fintype.card Q≤v k := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card hAll
  have hFiber (c : Components D (↑J)) (ha : c≠a) (hb : c≠b) (d) :
      m d=m c ↔ d=c := by
    rw [joinComponent_eq_iff D J f hf]
    simp [ha,hb]
  have hOff (c : Components D (↑J)) (ha : c≠a) (hb : c≠b) : v (m c)=w c := by
    have hp : componentPass A D H p (m c)=componentPass A D J p c := by
      ext x
      simp only [componentPass,Finset.mem_filter,Finset.mem_univ,true_and,hActive]
      change (∀ e∈externalActivity D J, m (componentVertex D J (D.tail e))=m c →
        A.act x (cycleTest D p e)≠x) ↔ _
      simp only [hFiber c ha hb]
    rw [show v (m c)=((componentPass A D H p (m c)).card:ℝ)/Fintype.card Q from rfl,hp]
    rfl
  let S := (Finset.univ.erase a).erase b
  let T := Finset.univ.erase k
  have hIn (c : Components D (↑J)) (hc : c∈S) : m c∈T := by
    obtain ⟨hb,ha,_⟩ := Finset.mem_erase.mp hc
    exact Finset.mem_erase.mpr ⟨fun h => ha ((hFiber c ha hb a).mp h.symm),Finset.mem_univ _⟩
  have hProducts : ∏ c∈S, w c = ∏ c∈T, v c := by
    apply Finset.prod_bij (fun c _ => m c)
    · exact hIn
    · intro c hc c' _ he
      obtain ⟨hb,ha,_⟩ := Finset.mem_erase.mp hc
      exact ((hFiber c ha hb c').mp he.symm).symm
    · intro y hy
      obtain ⟨c,rfl⟩ := joinComponent_surjective D J f y
      have hNe := (Finset.mem_erase.mp hy).1
      have ha : c≠a := fun h => hNe (congrArg m h)
      have hb : c≠b := fun h => hNe ((congrArg m h).trans hbk)
      exact ⟨c,Finset.mem_erase.mpr ⟨hb,Finset.mem_erase.mpr ⟨ha,Finset.mem_univ _⟩⟩,rfl⟩
    · intro c hc
      obtain ⟨hb,ha,_⟩ := Finset.mem_erase.mp hc
      exact (hOff c ha hb).symm
  have hOld : (∏ c, w c)=(∏ c∈S, w c)*w b*w a := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩),
      Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
  have hNew : (∏ c, v c)=(∏ c∈T, v c)*v k :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ k)).symm
  have hRemain : 0≤∏ c∈S, w c := Finset.prod_nonneg (fun c _ => (hw c).1)
  have hFactors : w b*w a≤1 := mul_le_one₀ (hw b).2 (hw a).1 (hw a).2
  have hTheta : 0≤((kernelSpins A).card:ℝ)/Fintype.card Q := by positivity
  rw [hOld,hNew,← hProducts]
  calc
    _ = (∏ c∈S, w c)*((((kernelSpins A).card:ℝ)/Fintype.card Q)*(w b*w a)) := by ring
    _ ≤ (∏ c∈S, w c)*v k :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hFactors hTheta).trans
        (by simpa using hMass)) hRemain

end Saf
