import OrientationPapers.ExteriorWordCoordinates
import OrientationPapers.RealGenericFan
import OrientationPapers.KoszulMonomials

namespace Papers.RealStress

open Papers.ShellingCohomology
open scoped BigOperators

variable {E V : Type} [Fintype E] [DecidableEq E] [AddCommGroup V] [Module ℝ V]

/-- List presentation of real alternating multilinear forms. The arity
condition lets insertion and deletion use ordinary lists with exact signs. -/
def IsRealForm (r : ℕ) (f : List V → ℝ) : Prop :=
  Alternates f ∧
  (∀ w, w.length≠r → f w=0) ∧
  ∀ p q (x y : V) (a b : ℝ),
    f (p++(a • x+b • y)::q)=a*f (p++x::q)+b*f (p++y::q)

def realFormSpace (V : Type) [AddCommGroup V] [Module ℝ V] (r : ℕ) :
    Submodule ℝ (List V → ℝ) where
  carrier := {f | IsRealForm r f}
  zero_mem' := by simp [IsRealForm,Alternates]
  add_mem' := by
    intro f g hf hg
    refine ⟨?_ ,?_ ,?_⟩
    · intro p x y q
      have f₀ := hf.1 p x y q
      have g₀ := hg.1 p x y q
      change (f (p++x::y::q)+g (p++x::y::q))+(f (p++y::x::q)+g (p++y::x::q))=0
      linarith
    · intro w h
      simp [Pi.add_apply,hf.2.1 w h,hg.2.1 w h]
    · intro p q x y a b
      simp only [Pi.add_apply,hf.2.2,hg.2.2]
      ring
  smul_mem' := by
    intro c f hf
    refine ⟨?_ ,?_ ,?_⟩
    · intro p x y q
      change c*f (p++x::y::q)+c*f (p++y::x::q)=0
      rw [← mul_add,hf.1,mul_zero]
    · intro w h
      change c*f w=0
      rw [hf.2.1 w h,mul_zero]
    · intro p q x y a b
      simp only [Pi.smul_apply,smul_eq_mul,hf.2.2]
      ring

theorem contract_form {r : ℕ} {f : List V → ℝ} (hf : IsRealForm (r+1) f) (x : V) :
    IsRealForm r (fun w => f (x::w)) := by
  refine ⟨?_ ,?_ ,?_⟩
  · intro p a b s
    exact hf.1 (x::p) a b s
  · intro w hw
    exact hf.2.1 (x::w) (by simpa using hw)
  · intro p q a b s t
    exact hf.2.2 (x::p) q a b s t

theorem contract_prefix {r : ℕ} {f : List V → ℝ} (hf : IsRealForm r f) (x : V)
    (vanishes : ∀ q, f (x::q)=0) :
    ∀ p q, f (p++x::q)=0 := by
  intro p
  induction p using List.reverseRecOn with
  | nil => exact vanishes
  | append_singleton p a ih =>
    intro q
    have h := hf.1 p a x q
    rw [ih (a::q),add_zero] at h
    simpa only [List.append_assoc,List.singleton_append] using h

theorem contract_neg_swap {r : ℕ} {f : List V → ℝ} (hf : IsRealForm r f) (x y : V) (q : List V) :
    f (x::y::q) = -f (y::x::q) := by
  have h := hf.1 [] x y q
  simpa using (eq_neg_of_add_eq_zero_left h)

def exponentSupport (J : Finset E) (a : E → ℕ) : Prop := ∀ e∉J, a e=0

def exponentDegree (a : E → ℕ) : ℕ := ∑ e, a e

def exponentPred (a : E → ℕ) (e : E) : E → ℕ :=
  fun j => if j=e then a j-1 else a j

def exponentSingle (e : E) : E → ℕ := fun j => if j=e then 1 else 0

theorem exponentPred_comm (a : E → ℕ) (e j : E) :
    exponentPred (exponentPred a e) j=exponentPred (exponentPred a j) e := by
  funext k
  by_cases ep : k=e <;> by_cases jp : k=j <;> simp [exponentPred,ep,jp]

theorem exponentPred_degree (a : E → ℕ) (e : E) (h : 0<a e) :
    exponentDegree (exponentPred a e)+1=exponentDegree a := by
  have at_e : exponentPred a e=a e-1 := by simp [exponentPred]
  have away (f : E) (hf : f∈(Finset.univ : Finset E).erase e) : exponentPred a e f=a f :=
    if_neg (Finset.mem_erase.mp hf).1
  unfold exponentDegree
  rw [← Finset.sum_erase_add Finset.univ a (Finset.mem_univ e),
    ← Finset.sum_erase_add Finset.univ (exponentPred a e) (Finset.mem_univ e),
    Finset.sum_congr rfl away,at_e]
  omega

private theorem exponentSingle_degree (e : E) : exponentDegree (exponentSingle e)=1 := by
  simp [exponentDegree,exponentSingle]

private theorem exponentSingle_pred (e : E) : exponentPred (exponentSingle e) e=0 := by
  funext j
  by_cases h : j=e <;> simp [exponentPred,exponentSingle,h]

/-- The homogeneous symmetric factor is expressed by coefficients indexed
by exponent vectors. Coefficients outside degree s or outside J vanish. -/
def koszulSpace (J : Finset E) (r s : ℕ) :
    Submodule ℝ ((E → ℕ) → List V → ℝ) where
  carrier := {f | (∀ a, IsRealForm r (f a)) ∧
    ∀ a, ¬(exponentDegree a=s ∧ exponentSupport J a) → f a=0}
  zero_mem' := by
    refine ⟨?_ ,fun _ _ => rfl⟩
    intro a
    exact (realFormSpace V r).zero_mem
  add_mem' := by
    intro f g hf hg
    refine ⟨fun a => (realFormSpace V r).add_mem (hf.1 a) (hg.1 a),?_⟩
    intro a h
    change f a+g a=0
    rw [hf.2 a h,hg.2 a h,add_zero]
  smul_mem' := by
    intro c f hf
    refine ⟨fun a => (realFormSpace V r).smul_mem c (hf.1 a),?_⟩
    intro a h
    change c • f a=0
    rw [hf.2 a h,smul_zero]

noncomputable def koszulOn (C : E → V) (J : Finset E)
    (f : (E → ℕ) → List V → ℝ) (a : E → ℕ) (w : List V) : ℝ :=
  ∑ e∈J, if 0<a e then f (exponentPred a e) (C e::w) else 0

theorem koszulOn_forms (C : E → V) (J : Finset E) {r s : ℕ}
    (f : koszulSpace (V := V) J (r+1) s) :
    koszulOn C J f.val∈koszulSpace (V := V) J r (s+1) := by
  classical
  refine ⟨?_ ,?_⟩
  · intro a
    have h (e : E) :
        (fun w => if 0<a e then f.val (exponentPred a e) (C e::w) else 0)∈realFormSpace V r := by
      by_cases hp : 0<a e
      · simpa only [if_pos hp] using contract_form (f.property.1 (exponentPred a e)) (C e)
      · simpa only [if_neg hp] using (realFormSpace V r).zero_mem
    change (fun w => ∑ e∈J, if 0<a e then f.val (exponentPred a e) (C e::w) else 0)
      ∈realFormSpace V r
    simpa only [Finset.sum_apply] using (realFormSpace V r).sum_mem (fun e _ => h e)
  · intro a illegal
    funext w
    unfold koszulOn
    apply Finset.sum_eq_zero
    intro e he
    by_cases active : 0<a e
    · rw [if_pos active]
      have off : ¬(exponentDegree (exponentPred a e)=s ∧ exponentSupport J (exponentPred a e)) := by
        rintro ⟨deg,sup⟩
        apply illegal
        refine ⟨by rw [← exponentPred_degree a e active,deg],?_⟩
        intro j oj
        have ne : j≠e := fun h => oj (h.symm ▸ he)
        simpa only [exponentPred,if_neg ne] using sup j oj
      rw [f.property.2 _ off]
      rfl
    · simp [active]

noncomputable def koszulMap (C : E → V) (J : Finset E) (r s : ℕ) :
    koszulSpace (V := V) J (r+1) s →ₗ[ℝ] koszulSpace (V := V) J r (s+1) where
  toFun f := ⟨koszulOn C J f.val,koszulOn_forms C J f⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    funext a w
    change koszulOn C J (f.val+g.val) a w=koszulOn C J f.val a w+koszulOn C J g.val a w
    rw [koszulOn,koszulOn,koszulOn,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by
      by_cases h : 0<a e <;> simp [h]
  map_smul' := by
    intro c f
    apply Subtype.ext
    funext a w
    change koszulOn C J (c • f.val) a w=c*koszulOn C J f.val a w
    rw [koszulOn,koszulOn,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by
      by_cases h : 0<a e <;> simp [h]

private theorem koszul_square_at (C : E → V) (J : Finset E) {r : ℕ}
    (f : (E → ℕ) → List V → ℝ) (alt : ∀ a, IsRealForm r (f a)) (a : E → ℕ) (w : List V) :
    koszulOn C J (koszulOn C J f) a w=0 := by
  classical
  let b (e e' : E) := if 0<a e then
    if 0<exponentPred a e e' then f (exponentPred (exponentPred a e) e') (C e'::C e::w) else 0 else 0
  have expand : koszulOn C J (koszulOn C J f) a w=∑ e∈J, ∑ j∈J, b e j := by
    unfold koszulOn
    exact Finset.sum_congr rfl fun e _ => by
      by_cases h : 0<a e <;> simp [b,h]
  have opp (e j : E) : b e j+b j e=0 := by
    by_cases same : e=j
    · subst j
      have zero : f (exponentPred (exponentPred a e) e) (C e::C e::w)=0 := by
        have h := (alt (exponentPred (exponentPred a e) e)).1 [] (C e) (C e) w
        simp only [List.nil_append] at h
        linarith
      simp [b,zero]
    · have equal := exponentPred_comm a e j
      by_cases ep : 0<a e <;> by_cases jp : 0<a j <;>
        simp [b,exponentPred,same,Ne.symm same,ep,jp,← equal,contract_neg_swap (alt _)]
  rw [expand]
  have sum_zero : (∑ e∈J,∑ j∈J, b e j+b j e)=0 := by simp [opp]
  rw [Finset.sum_congr rfl (fun e _ => Finset.sum_add_distrib),Finset.sum_add_distrib,
    Finset.sum_comm (s := J) (t := J) (f := fun e j => b j e)] at sum_zero
  linarith

theorem koszulMap_square (C : E → V) (J : Finset E) (r s : ℕ)
    (f : koszulSpace (V := V) J (r+2) s) :
    koszulMap C J r (s+1) (koszulMap C J (r+1) s f)=0 := by
  apply Subtype.ext
  funext a w
  exact koszul_square_at C J f.val f.property.1 a w

noncomputable def koszulProject (J K : Finset E) (r s : ℕ) :
    koszulSpace (V := V) J r s →ₗ[ℝ] koszulSpace (V := V) K r s where
  toFun f := ⟨fun a => if exponentSupport K a then f.val a else 0,by
    classical
    refine ⟨?_ ,?_⟩
    · intro a
      by_cases h : exponentSupport K a
      · simpa [h] using f.property.1 a
      · simpa [h] using (realFormSpace V r).zero_mem
    · intro a invalid
      by_cases h : exponentSupport K a
      · rw [if_pos h]
        apply f.property.2
        exact fun good => invalid ⟨good.1,h⟩
      · simp [h]⟩
  map_add' := by
    classical
    intro f g
    apply Subtype.ext
    funext a w
    by_cases h : exponentSupport K a <;> simp [h]
  map_smul' := by
    classical
    intro c f
    apply Subtype.ext
    funext a w
    by_cases h : exponentSupport K a <;> simp [h]

/-- Symmetric restriction deletes the monomials that use a lost face
coordinate. A summand contracting that coordinate acquires positive
exponent there, so the maps commute with exterior contraction. -/
theorem koszulProject_comm (C : E → V) {J K : Finset E} (sub : K⊆J) (r s : ℕ)
    (f : koszulSpace (V := V) J (r+1) s) :
    koszulProject J K r (s+1) (koszulMap C J r s f)=
      koszulMap C K r s (koszulProject J K (r+1) s f) := by
  classical
  apply Subtype.ext
  funext a w
  change (if exponentSupport K a then koszulOn C J f.val a w else 0)=
    koszulOn C K (fun a => if exponentSupport K a then f.val a else 0) a w
  have pred (e : E) (he : e∈K) :
      exponentSupport K (exponentPred a e) ↔ exponentSupport K a := by
    unfold exponentSupport
    apply forall_congr'
    intro j
    by_cases hj : j∈K
    · simp [hj]
    · have ne : j≠e := fun eq => hj (eq.symm ▸ he)
      simp [hj,exponentPred,ne]
  by_cases support : exponentSupport K a
  · rw [if_pos support,koszulOn,koszulOn]
    rw [← Finset.sum_subset sub (fun e _ h => by simp [support e h])]
    apply Finset.sum_congr rfl
    intro e he
    simp [pred e he,support]
  · rw [if_neg support,koszulOn]
    symm
    apply Finset.sum_eq_zero
    intro e he
    simp [pred e he,support]

noncomputable def formAsConstant (J : Finset E) (r : ℕ) :
    realFormSpace V r →ₗ[ℝ] koszulSpace (V := V) J r 0 where
  toFun f := ⟨fun a => if a=0 then f.val else 0,by
    classical
    constructor
    · intro a
      by_cases h : a=0
      · simpa [h] using f.property
      · simpa [h] using (realFormSpace V r).zero_mem
    · intro a invalid
      by_cases h : a=0
      · subst a
        exact (invalid ⟨by simp [exponentDegree],fun _ _ => rfl⟩).elim
      · simp [h]⟩
  map_add' := by
    classical
    intro f g
    apply Subtype.ext
    funext a w
    by_cases h : a=0 <;> simp [h]
  map_smul' := by
    classical
    intro c f
    apply Subtype.ext
    funext a w
    by_cases h : a=0 <;> simp [h]

theorem formAsConstant_bijective (J : Finset E) (r : ℕ) :
    Function.Bijective (formAsConstant (V := V) J r) := by
  classical
  constructor
  · intro f g eq
    apply Subtype.ext
    have e := congrFun (congrArg Subtype.val eq) 0
    simpa [formAsConstant] using e
  · intro f
    refine ⟨⟨f.val 0,f.property.1 0⟩,?_⟩
    apply Subtype.ext
    funext a w
    by_cases h : a=0
    · subst a
      simp [formAsConstant]
    · have positive : exponentDegree a≠0 := by
        intro e
        apply h
        funext j
        have le : a j≤exponentDegree a := Finset.single_le_sum (fun k _ => Nat.zero_le (a k))
          (Finset.mem_univ j)
        simpa [e] using le
      have zero := f.property.2 a (fun h => positive h.1)
      simp [formAsConstant,h,zero]

/-- At symmetric degree zero the kernel is exactly the annihilator
coefficient space: inserting any column on the face in any slot gives
zero. This identifies the first arrow of the local stress resolution. -/
theorem constant_koszul_kernel (C : E → V) (J : Finset E) (r : ℕ)
    (f : realFormSpace V (r+1)) :
    koszulMap C J r 0 (formAsConstant J (r+1) f)=0 ↔
      ∀ e∈J, ∀ p q, f.val (p++C e::q)=0 := by
  classical
  constructor
  · intro zero e he
    apply contract_prefix f.property
    intro w
    have h := congrFun (congrFun (congrArg Subtype.val zero) (exponentSingle e)) w
    change (∑ j∈J, if 0<exponentSingle e j then
      (if exponentPred (exponentSingle e) j=0 then f.val (C j::w) else 0) else 0)=0 at h
    rw [Finset.sum_eq_single e] at h
    · simpa [exponentSingle,exponentSingle_pred] using h
    · intro j _ hj
      simp [exponentSingle,hj]
    · intro notin
      exact (notin he).elim
  · intro vanishes
    apply Subtype.ext
    funext a w
    change (∑ e∈J, if 0<a e then
      (if exponentPred a e=0 then f.val (C e::w) else 0) else 0)=0
    exact Finset.sum_eq_zero fun e he => by
      have h := vanishes e he [] w
      simp [h]

end Papers.RealStress
