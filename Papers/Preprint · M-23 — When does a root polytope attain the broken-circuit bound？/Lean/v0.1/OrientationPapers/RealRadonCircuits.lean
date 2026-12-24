import Mathlib

namespace Papers.RealRadon

open scoped BigOperators

variable {E V : Type} [Fintype E] [DecidableEq E]
  [AddCommGroup V] [Module ℝ V]

def weightSupport (v : E → ℝ) : Finset E :=
  Finset.univ.filter (fun e => v e≠0)

@[simp] theorem mem_weightSupport (v : E → ℝ) (e : E) : e∈weightSupport v ↔ v e≠0 := by
  simp [weightSupport]

def combination (C : E → V) : (E → ℝ) →ₗ[ℝ] V where
  toFun := fun w => ∑ e, w e • C e
  map_add' := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro a w
    simp [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

def FaceIndependent (C : E → V) (S : Finset E) : Prop :=
  ∀ w, weightSupport w⊆S → combination C w=0 → w=0

def RealCircuit (C : E → V) (S : Finset E) : Prop :=
  (¬FaceIndependent C S) ∧ ∀ T⊂S, FaceIndependent C T

def Conforms (v w : E → ℝ) : Prop :=
  ∀ e, (0<v e → 0<w e) ∧ (v e<0 → w e<0)

def positives (v : E → ℝ) : Finset E := Finset.univ.filter (fun e => 0<v e)
def negatives (v : E → ℝ) : Finset E := Finset.univ.filter (fun e => v e<0)

def RayRelation (C : E → V) (S : Finset E) (v : E → ℝ) : Prop :=
  weightSupport v=S ∧ v≠0 ∧ combination C v=0

private theorem support_subset_of_conforms {v w : E → ℝ} (h : Conforms v w) :
    weightSupport v⊆weightSupport w := by
  intro e he
  rw [mem_weightSupport] at he ⊢
  rcases lt_or_gt_of_ne he with hn | hp
  · exact ne_of_lt ((h e).2 hn)
  · exact ne_of_gt ((h e).1 hp)

theorem least_list {I : Type} (L : List I) (value : I → ℝ) (ne : L≠[]) :
    ∃ i∈L, ∀ j∈L, value i≤value j := by
  induction L with
  | nil => exact (ne rfl).elim
  | cons a L ih =>
    by_cases empty : L=[]
    · exact ⟨a,List.mem_cons_self,fun j hj => by
        have eq : j=a := by simpa [empty] using hj
        rw [eq]⟩
    · obtain ⟨i,hi,low⟩ := ih empty
      by_cases aFirst : value a≤value i
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_rfl
        · exact aFirst.trans (low j hj)
      · refine ⟨i,List.mem_cons_of_mem _ hi,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_of_not_ge aFirst
        · exact low j hj

/-- A nonzero feasible dependence contains a conformal circuit.
Choose minimum support inside its closed sign orthant, and use
a smallest positive ratio to reduce the support if it is not
already a circuit. This argument uses real coefficients directly. -/
theorem real_conformal_circuit (C : E → V) (w : E → ℝ)
    (dep : combination C w=0) (nz : w≠0) :
    ∃ S v, RealCircuit C S ∧ RayRelation C S v ∧ Conforms v w := by
  classical
  let good (k : ℕ) := ∃ v : E → ℝ,
    (weightSupport v).card=k ∧ v≠0 ∧ combination C v=0 ∧ Conforms v w
  have existsGood : ∃ k, good k := ⟨_,w,rfl,nz,dep,fun _ => ⟨id,id⟩⟩
  let c := Nat.find existsGood
  obtain ⟨v,size,vNz,vZero,conformal⟩ := Nat.find_spec existsGood
  let S := weightSupport v
  refine ⟨S,v,⟨?_ ,?_⟩,⟨rfl,vNz,vZero⟩,conformal⟩
  · intro ind
    exact vNz (ind v (fun _ h => h) vZero)
  · intro T tS
    by_contra fail
    have witness : ∃ y : E → ℝ, weightSupport y⊆T ∧ combination C y=0 ∧ y≠0 := by
      by_contra! none
      exact fail (fun y ys yz => none y ys yz)
    obtain ⟨y,yT,yZero,yNz⟩ := witness
    obtain ⟨a,ya⟩ : ∃ a, y a≠0 := by by_contra! no; exact yNz (funext no)
    have va : v a≠0 := (mem_weightSupport _ _).mp (tS.le (yT ((mem_weightSupport _ _).mpr ya)))
    let u : E → ℝ := if 0<v a*y a then y else -y
    have uZero : combination C u=0 := by
      by_cases pos : 0<v a*y a <;> simp [u,pos,yZero]
    have uT : weightSupport u⊆T := by
      intro e hu
      rw [mem_weightSupport] at hu
      apply yT
      rw [mem_weightSupport]
      intro eq
      by_cases pos : 0<v a*y a <;> simp [u,pos,eq] at hu
    have positive : 0<v a*u a := by
      by_cases pos : 0<v a*y a
      · simpa [u,pos] using pos
      · have nonzero := mul_ne_zero va ya
        have negative : v a*y a<0 := lt_of_le_of_ne (le_of_not_gt pos) nonzero
        simp [u,pos,mul_neg,negative]
    let A := Finset.univ.filter (fun e => 0<v e*u e)
    have active (e : E) : e∈A ↔ 0<v e*u e := by simp [A]
    have ne : A.toList≠[] := by
      have h : a∈A.toList := Finset.mem_toList.mpr ((active a).mpr positive)
      intro e
      simp [e] at h
    obtain ⟨i,hi,minimum⟩ := least_list A.toList (fun e => v e/u e) ne
    let t := v i/u i
    have prod : 0<v i*u i := (active i).mp (Finset.mem_toList.mp hi)
    have ui : u i≠0 := fun h => by simp [h] at prod
    have vi : v i≠0 := fun h => by simp [h] at prod
    have tp : 0<t := by
      rcases lt_or_gt_of_ne ui with neg | pos
      · have hv : v i<0 := by
          by_contra! h
          exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h neg.le)) prod
        exact div_pos_of_neg_of_neg hv neg
      · have hv : 0<v i := by
          by_contra! h
          exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h pos.le)) prod
        exact div_pos hv pos
    let r : E → ℝ := v-t • u
    have rZero : combination C r=0 := by simp [r,map_sub,map_smul,vZero,uZero]
    have ri : r i=0 := by
      change v i-(v i/u i)*u i=0
      rw [div_mul_cancel₀ _ ui,sub_self]
    have signs (e : E) :
        (v e=0 → r e=0) ∧ (0<v e → 0≤r e) ∧ (v e<0 → r e≤0) := by
      have atE : r e=v e-t*u e := rfl
      refine ⟨?_ ,?_ ,?_⟩
      · intro v0
        have u0 : u e=0 := by
          by_contra h
          exact ((mem_weightSupport _ _).mp (tS.le (uT ((mem_weightSupport _ _).mpr h)))) v0
        rw [atE,v0,u0,mul_zero,sub_zero]
      · intro vp
        by_cases up : 0<u e
        · have he := Finset.mem_toList.mpr ((active e).mpr (mul_pos vp up))
          have le := (le_div_iff₀ up).mp (minimum e he)
          rw [atE]
          linarith
        · have h := mul_nonpos_of_nonneg_of_nonpos tp.le (le_of_not_gt up)
          rw [atE]
          linarith
      · intro vn
        by_cases un : u e<0
        · have he := Finset.mem_toList.mpr ((active e).mpr (mul_pos_of_neg_of_neg vn un))
          have ge := (le_div_iff_of_neg un).mp (minimum e he)
          rw [atE]
          linarith
        · have h := mul_nonneg tp.le (le_of_not_gt un)
          rw [atE]
          linarith
    have rSign : Conforms r v := by
      intro e
      have h := signs e
      constructor
      · intro rp
        rcases lt_trichotomy (v e) 0 with vn | eq | vp
        · exact (not_lt_of_ge (h.2.2 vn) rp).elim
        · exact (ne_of_gt rp (h.1 eq)).elim
        · exact vp
      · intro rn
        rcases lt_trichotomy (v e) 0 with vn | eq | vp
        · exact vn
        · exact (ne_of_lt rn (h.1 eq)).elim
        · exact (not_lt_of_ge (h.2.1 vp) rn).elim
    have reduced : weightSupport r ⊂ S := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨support_subset_of_conforms rSign,?_⟩
      intro eq
      exact (mem_weightSupport _ _).mp (eq.symm ▸ (mem_weightSupport v i).mpr vi) ri
    obtain ⟨j,jS,jT⟩ : ∃ j∈S, j∉T := by
      by_contra! no
      exact (not_le_of_gt (Finset.card_lt_card tS)) (Finset.card_le_card no)
    have rNz : r≠0 := by
      intro h
      have u0 : u j=0 := by by_contra ne; exact jT (uT ((mem_weightSupport _ _).mpr ne))
      have z := congrFun h j
      change v j-t*u j=0 at z
      rw [u0,mul_zero,sub_zero] at z
      exact ((mem_weightSupport v j).mp jS) z
    have goodR : good (weightSupport r).card :=
      ⟨r,rfl,rNz,rZero,fun e => ⟨fun h => (conformal e).1 ((rSign e).1 h),
        fun h => (conformal e).2 ((rSign e).2 h)⟩⟩
    have bound := Nat.find_min' existsGood goodR
    have shorter := Finset.card_lt_card reduced
    exact (not_le_of_gt (size ▸ shorter)) bound

end Papers.RealRadon
