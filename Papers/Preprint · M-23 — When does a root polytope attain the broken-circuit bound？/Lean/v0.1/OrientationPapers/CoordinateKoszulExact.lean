import OrientationPapers.CoordinateKoszulHomotopy

namespace Papers.RealStress

open Papers.ShellingCohomology
open scoped BigOperators

variable {d : ℕ}
local notation "Letter" => Fin d
local notation "Exponent" => Letter → ℕ
local notation "Coefficients" => Exponent → List Letter → ℝ

def CoordinateHomogeneous (A : Finset Letter) (r s : ℕ) (f : Coefficients) : Prop :=
  (∀ a, Cochain (fun _ => True) r (f a)) ∧
  ∀ a, ¬(exponentDegree a=s ∧ exponentSupport A a) → f a=0

private theorem positivePivot_mem {A : Finset Letter} {m : Exponent} {e : Letter}
    (h : positivePivot A m=some e) : e∈A := by
  classical
  by_cases good : ∃ j∈A, 0<m j
  · obtain ⟨i,hit,mem,_⟩ := positivePivot_spec A m good
    exact (Option.some.inj (hit.symm.trans h)) ▸ mem
  · simp [positivePivot,good] at h

private theorem exponentDegree_mul (a : Exponent) (e : Letter) :
    exponentDegree (multiplyExponent a e)=exponentDegree a+1 := by
  have off (j : Letter) (h : j∈(Finset.univ : Finset Letter).erase e) :
      multiplyExponent a e j=a j := if_neg (Finset.mem_erase.mp h).1
  unfold exponentDegree
  rw [← Finset.sum_erase_add Finset.univ (multiplyExponent a e) (Finset.mem_univ e),
    ← Finset.sum_erase_add Finset.univ a (Finset.mem_univ e),Finset.sum_congr rfl off]
  simp [multiplyExponent,Nat.add_assoc]

private theorem support_mul_iff (A : Finset Letter) (a : Exponent) (e : Letter) (mem : e∈A) :
    exponentSupport A (multiplyExponent a e) ↔ exponentSupport A a := by
  unfold exponentSupport
  constructor <;> intro h j outside
  · have ne : j≠e := fun eq => outside (eq.symm ▸ mem)
    simpa only [multiplyExponent,if_neg ne] using h j outside
  · have ne : j≠e := fun eq => outside (eq.symm ▸ mem)
    simpa only [multiplyExponent,if_neg ne] using h j outside

private theorem pivotRemoval_zero (e : Letter) (w : List Letter) :
    pivotRemoval e 0 w=0 := by
  have keep : Papers.RealStress.retainIfAbsent e (0 : List Letter → ℝ)=0 := by
    funext w
    simp [Papers.RealStress.retainIfAbsent]
  have zero (q : List Letter) : coboundary q (0 : List Letter → ℝ)=0 := by
    induction q with
    | nil => rfl
    | cons a q ih => simp [coboundary,ih]
  simp [pivotRemoval,keep,zero]

theorem coordinateHomotopy_homogeneous (A : Finset Letter) (r s : ℕ)
    (f : Coefficients) (hf : CoordinateHomogeneous A r (s+1) f) :
    CoordinateHomogeneous A (r+1) s (coordinateHomotopy A f) := by
  have alternating := coordinateHomotopy_alt A (fun a => (hf.1 a).1)
  refine ⟨?_ ,?_⟩
  · intro a
    refine ⟨alternating a,?_⟩
    intro w h
    have len : w.length≠r+1 := h.resolve_right (by simp)
    unfold coordinateHomotopy
    split
    · rfl
    · rename_i e _
      by_cases present : e∈w
      · rw [pivotRemoval,if_pos present]
        have terms : coboundary w (Papers.RealStress.retainIfAbsent e (f (multiplyExponent a e)))=
            coboundary w (0 : List Letter → ℝ) := by
          apply coboundary_ext
          intro t _ ht
          have no : t.length≠r := fun eq => len (by omega)
          have z := (hf.1 (multiplyExponent a e)).2 t (.inl no)
          simp [Papers.RealStress.retainIfAbsent,z]
        rw [terms]
        induction w with
        | nil => rfl
        | cons a w ih => simp [coboundary,ih]
      · exact pivotRemoval_absent present _
  · intro a illegal
    funext w
    unfold coordinateHomotopy
    split
    · rfl
    · rename_i e pe
      have eA := positivePivot_mem pe
      have no : ¬(exponentDegree (multiplyExponent a e)=s+1 ∧
          exponentSupport A (multiplyExponent a e)) := by
        rw [exponentDegree_mul,support_mul_iff A a e eA]
        exact fun h => illegal ⟨by omega,h.2⟩
      rw [hf.2 _ no]
      exact pivotRemoval_zero _ _

/-- On positive symmetric degrees every closed homogeneous coordinate
family has a homogeneous preimage, including the last symmetric term
whose next exterior degree is zero. -/
theorem coordinate_positive_exact (A : Finset Letter) (r s : ℕ) (f : Coefficients)
    (hf : CoordinateHomogeneous A r (s+1) f) (closed : coordinateDifferential A f=0) :
    ∃ g : Coefficients, CoordinateHomogeneous A (r+1) s g ∧ coordinateDifferential A g=f := by
  refine ⟨coordinateHomotopy A f,coordinateHomotopy_homogeneous A r s f hf,?_⟩
  funext a w
  by_cases valid : exponentDegree a=s+1 ∧ exponentSupport A a
  · have some : ∃ e∈A, 0<coordinateDegree a w e := by
      by_contra! zero
      have all (e : Letter) : a e=0 := by
        by_cases h : e∈A
        · specialize zero e h
          unfold coordinateDegree at zero
          omega
        · exact valid.2 e h
      have e : exponentDegree a=0 := by simp [exponentDegree,all]
      omega
    have identity := coordinateKoszul_homotopy A f (fun a => (hf.1 a).1) a w some
    rw [closed] at identity
    have z : coordinateHomotopy A 0 a w=0 := by
      unfold coordinateHomotopy
      split
      · rfl
      · exact pivotRemoval_zero _ _
    rwa [z,add_zero] at identity
  · rw [hf.2 a valid]
    unfold coordinateDifferential
    apply Finset.sum_eq_zero
    intro e mem
    by_cases pos : 0<a e
    · rw [if_pos pos]
      have bad : ¬(exponentDegree (exponentPred a e)=s ∧ exponentSupport A (exponentPred a e)) := by
        intro good
        apply valid
        refine ⟨by rw [← exponentPred_degree a e pos,good.1],?_⟩
        intro j outside
        have neq : j≠e := fun eq => outside (eq.symm ▸ mem)
        simpa only [exponentPred,if_neg neq] using good.2 j outside
      rw [(coordinateHomotopy_homogeneous A r s f hf).2 _ bad]
      rfl
    · simp [pos]

/-- Exactness at the terminal symmetric term with scalar exterior factor.
There is no extra differential from this term. -/
theorem coordinate_terminal_surjective (A : Finset Letter) (s : ℕ) (f : Coefficients)
    (hf : CoordinateHomogeneous A 0 (s+1) f) :
    ∃ g : Coefficients, CoordinateHomogeneous A 1 s g ∧ coordinateDifferential A g=f := by
  apply coordinate_positive_exact A 0 s f hf
  funext a w
  unfold coordinateDifferential
  apply Finset.sum_eq_zero
  intro e _
  have z := (hf.1 (exponentPred a e)).2 (e::w) (.inl (by simp))
  simp [z]

end Papers.RealStress
