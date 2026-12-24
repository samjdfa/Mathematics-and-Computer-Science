import OrientationPapers.SupportingWalls
import OrientationPapers.SquareChartSolve
import Mathlib

namespace Papers.StressChase

open Papers.RadonSupport Papers.ConeIndicators Papers.RationalLift
open scoped BigOperators

variable {E : Type} [DecidableEq E]

private theorem bracket_swap (A : List E) (B : List Nat) (C : E → Nat → Int)
    (v : Nat → Int) (w : E → Int) :
    bracket B v (fun k => bracket A w (fun e => C e k)) =
      bracket A w (fun e => bracket B v (C e)) := by
  have factor {X : Type} (L : List X) (f : X → Int) (c : Int) :
      (L.map fun a => c*f a).sum=c*(L.map f).sum := by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih,Int.mul_add]
  have add {X : Type} (L : List X) (f g : X → Int) :
      (L.map fun a => f a+g a).sum=(L.map f).sum+(L.map g).sum := by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih]; omega
  induction A with
  | nil => induction B <;> simp_all [bracket]
  | cons e A ih =>
    change (B.map fun k => v k*(w e*C e k+bracket A w (fun f => C f k))).sum =
      w e*bracket B v (C e)+bracket A w (fun e => bracket B v (C e))
    simp_rw [Int.mul_add,Int.mul_left_comm (v _) (w e)]
    rw [add,factor]
    change w e*bracket B v (C e)+bracket B v (fun k => bracket A w (fun f => C f k))=_
    rw [ih]

private theorem bracket_congr {X : Type} (L : List X) (v a b : X → Int)
    (h : ∀ i∈L, a i=b i) : bracket L v a=bracket L v b := by
  unfold bracket
  apply congrArg List.sum
  exact List.map_congr_left (fun i hi => by rw [h i hi])

private theorem bracket_zero_of_zero {X : Type} (L : List X) (v a : X → Int)
    (h : ∀ i∈L, a i=0) : bracket L v a=0 := by
  rw [bracket_congr L v a (fun _ => 0) h]
  induction L <;> simp_all [bracket]

/-- The transposed local column chart solves arbitrary face
evaluations. Injectivity of the transpose follows from solving
the original chart against every coordinate delta. -/
theorem integral_face_duals (S : List E) (C : E → Nat → Int) (sn : S.Nodup)
    (ind : Independent S C S) :
    ∃ R : List Nat, R.Nodup ∧ R.length=S.length ∧ (∀ i∈R, ∃ e∈S, C e i≠0) ∧
      ∀ e∈S, ∃ d≠0, ∃ v, Supported R v ∧
        ∀ j∈S, bracket R v (C j)=d*(if e=j then 1 else 0) := by
  obtain ⟨R,rn,len,active,inject⟩ := independent_coordinate_rows S C sn ind
  have original (v : E → Int) (vs : Supported S v)
      (eq : ∀ k∈R, bracket S v (fun j => C j k)=0) : ∀ j, v j=0 :=
    inject v vs eq
  have transposed (v : ℕ → Int) (vs : Supported R v)
      (eq : ∀ j∈S, bracket R v (C j)=0) : ∀ k, v k=0 := by
    intro k
    by_cases rk : k∈R
    · obtain ⟨d,dp,w,ws,we⟩ := square_chart_solve S R C sn rn len.symm original (delta k 1)
      have left := bracket_congr R v (fun i => bracket S w (fun j => C j i))
        (fun i => delta k d i) (fun i hi => by rw [we i hi]; by_cases eq : i=k <;> simp [delta,eq])
      have zero := bracket_zero_of_zero S w (fun j => bracket R v (C j)) eq
      rw [bracket_swap,zero] at left
      have eval : bracket R v (delta k d)=d*v k := by
        have h := evaluation_single R rn (fun j (_ : Nat) => v j) k rk d 0
        change bracket R (delta k d) v=d*v k at h
        rw [← h]
        unfold bracket
        apply congrArg List.sum
        exact List.map_congr_left (fun i _ => Int.mul_comm _ _)
      rw [eval] at left
      exact (Int.mul_eq_zero.mp left.symm).resolve_left dp
    · exact vs k rk
  refine ⟨R,rn,len,active,?_⟩
  intro e he
  obtain ⟨d,dp,v,sup,eq⟩ := square_chart_solve R S (fun i j => C j i)
    rn sn len transposed (delta e 1)
  exact ⟨d,dp,v,sup,fun j hj => by simpa [delta,eq_comm] using eq j hj⟩

abbrev RealCoordinate (d : ℕ) := Fin d → ℝ
abbrev CoordinateFunctional (d : ℕ) := RealCoordinate d →ₗ[ℝ] ℝ

def restrictedColumn (d : ℕ) (C : E → Nat → Int) (j : E) : RealCoordinate d :=
  fun k => (C j k.val : ℝ)

private def rowFunctional (d : ℕ) (k : ℕ) : CoordinateFunctional d :=
  if h : k<d then LinearMap.proj (⟨k,h⟩ : Fin d) else 0

private def coordinateRowsFunctional (d : ℕ) (R : List Nat) (v : Nat → Int) :
    CoordinateFunctional d :=
  (R.map fun k => (v k : ℝ) • rowFunctional d k).sum

private theorem coordinateRowsFunctional_evaluate (d : ℕ) (R : List Nat) (v : Nat → Int)
    (coord : ∀ k∈R, k<d) (C : E → Nat → Int) (j : E) :
    coordinateRowsFunctional d R v (restrictedColumn d C j)=(bracket R v (C j) : ℝ) := by
  induction R with
  | nil => simp [coordinateRowsFunctional,bracket]
  | cons a R ih =>
    have aD := coord a List.mem_cons_self
    have tail := ih (fun k hk => coord k (List.mem_cons_of_mem _ hk))
    simp [coordinateRowsFunctional,bracket] at tail
    simp [coordinateRowsFunctional,bracket,rowFunctional,aD,restrictedColumn,tail]

/-- Evaluating real linear forms on a face's columns has a right
inverse with rational coefficients supported on the chosen minor. -/
theorem real_face_duals (d : ℕ) (S : List E) (C : E → Nat → Int)
    (sn : S.Nodup) (ind : Independent S C S) (coords : ∀ j∈S, FiniteCoordinates d (C j)) :
    ∃ phi : (j : {j : E // j∈S}) → CoordinateFunctional d,
      ∀ j k, phi j (restrictedColumn d C k.val)=if j=k then 1 else 0 := by
  classical
  obtain ⟨R,_,_,active,solvers⟩ := integral_face_duals S C sn ind
  have bound (k : Nat) (hk : k∈R) : k<d := by
    obtain ⟨j,hj,nonzero⟩ := active k hk
    by_contra! no
    exact nonzero (coords j hj k no)
  have each (e : {j : E // j∈S}) :
      ∃ φ : CoordinateFunctional d, ∀ j : {j : E // j∈S},
        φ (restrictedColumn d C j.val)=if e=j then 1 else 0 := by
    obtain ⟨a,ap,v,_,eval⟩ := solvers e.val e.property
    refine ⟨(a : ℝ)⁻¹ • coordinateRowsFunctional d R v,?_⟩
    intro j
    have apR : (a : ℝ)≠0 := by exact_mod_cast ap
    rw [LinearMap.smul_apply,smul_eq_mul,coordinateRowsFunctional_evaluate d R v bound C j.val,
      eval j.val j.property]
    by_cases eq : e=j
    · subst j
      simpa using inv_mul_cancel₀ apR
    · have ve : e.val≠j.val := fun h => eq (Subtype.ext h)
      simp [eq,ve]
  choose phi eq using each
  exact ⟨phi,eq⟩

noncomputable def realFaceEval (d : ℕ) (S : List E) (C : E → Nat → Int) :
    CoordinateFunctional d →ₗ[ℝ] ({j : E // j∈S} → ℝ) where
  toFun := fun f j => f (restrictedColumn d C j.val)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem realFaceEval_surjective (d : ℕ) (S : List E) (C : E → Nat → Int)
    (sn : S.Nodup) (ind : Independent S C S) (coords : ∀ j∈S, FiniteCoordinates d (C j)) :
    Function.Surjective (realFaceEval d S C) := by
  classical
  let B := S.toFinset
  letI : Fintype {j : E // j∈S} := Fintype.ofFinset B (by intro j; simp [B])
  obtain ⟨φ,φEq⟩ := real_face_duals d S C sn ind coords
  intro a
  refine ⟨∑ j, a j • φ j,?_⟩
  funext i
  change (∑ j, a j • φ j) (restrictedColumn d C i.val)=a i
  rw [LinearMap.sum_apply,Finset.sum_eq_single i]
  · simp [φEq]
  · intro j _ ne
    simp [φEq,ne]
  · simp

/-- The annihilator dimension in the stress complex is exactly
the ambient rank minus the cardinality of the face. -/
theorem realFaceEval_kernel_dimension (d : ℕ) (S : List E) (C : E → Nat → Int)
    (sn : S.Nodup) (ind : Independent S C S) (coords : ∀ j∈S, FiniteCoordinates d (C j)) :
    Module.finrank ℝ (LinearMap.ker (realFaceEval d S C))=d-S.length := by
  classical
  let B := S.toFinset
  letI : Fintype {j : E // j∈S} := Fintype.ofFinset B (by intro j; simp [B])
  let A := realFaceEval d S C
  have range : LinearMap.range A=⊤ :=
    LinearMap.range_eq_top.mpr (realFaceEval_surjective d S C sn ind coords)
  have rank := LinearMap.finrank_range_add_finrank_ker A
  have faceCard : Fintype.card {j : E // j∈S}=S.length := by
    have c := Fintype.card_ofFinset B (by intro j; simp [B])
    simpa [B,List.toFinset_card_of_nodup sn] using c
  have ambient : Module.finrank ℝ (CoordinateFunctional d)=d := by
    change Module.finrank ℝ (Module.Dual ℝ (RealCoordinate d))=d
    rw [Subspace.dual_finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  rw [range,Submodule.finrank_top,Module.finrank_fintype_fun_eq_card,faceCard,ambient] at rank
  change Module.finrank ℝ A.ker=d-S.length
  omega

end Papers.StressChase
