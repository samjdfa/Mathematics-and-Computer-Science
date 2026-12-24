import OrientationPapers.EliminateInequalities
import OrientationPapers.VisibleFacets

namespace Papers.RationalLift

open Papers.GenericFanPoints (linearForm)
open Papers.ExtremalRoot
open Papers.RadonSupport

variable {V E : Type} [DecidableEq E]

/-- Fourier–Motzkin inequalities with a homogeneous linear
right-hand side in the retained point. -/
structure ParametricRow (V : Type) (n : ℕ) where
  coeff : Fin n → Int
  rhs : IntegralFunctional V

def ParametricRow.atPoint (q : V → Int) (r : ParametricRow V n) : Inequality n :=
  ⟨r.coeff,r.rhs.apply q⟩

def linearCombination (a b : Int) (f g : IntegralFunctional V) : IntegralFunctional V where
  apply := fun q => a*f.apply q+b*g.apply q
  zero := by simp [f.zero,g.zero]
  add := by intro x y; rw [f.add,g.add]; ring
  scale := by intro c x; rw [f.scale,g.scale]; ring

def zeroFunctional (V : Type) : IntegralFunctional V :=
  ⟨fun _ => 0,rfl,by intros; simp,by intros; simp⟩

def evalFunctional (j : V) : IntegralFunctional V :=
  ⟨fun x => x j,rfl,by intros; rfl,by intros; rfl⟩

def negFunctional (f : IntegralFunctional V) : IntegralFunctional V :=
  linearCombination (-1) 0 f (zeroFunctional V)

def projectParametric {n : ℕ} (R : List (ParametricRow V (n+1))) : List (ParametricRow V n) :=
  ((R.filter fun r => decide (r.coeff 0=0)).map fun r =>
    ⟨fun j => r.coeff j.succ,r.rhs⟩) ++
  (R.filter fun r => decide (0<r.coeff 0)).flatMap fun l =>
    (R.filter fun r => decide (r.coeff 0<0)).map fun u =>
      ⟨fun j => (-u.coeff 0)*l.coeff j.succ+(l.coeff 0)*u.coeff j.succ,
        linearCombination (-u.coeff 0) (l.coeff 0) l.rhs u.rhs⟩

private theorem atPoint_filter (q : V → Int) (p : Int → Bool)
    (R : List (ParametricRow V (n+1))) :
    (R.filter (fun r => p (r.coeff 0))).map (ParametricRow.atPoint q) =
      (R.map (ParametricRow.atPoint q)).filter (fun r => p (r.coeff 0)) := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    cases h : p (r.coeff 0) <;> simp [ParametricRow.atPoint,h,ih]

private theorem atPoint_flatMap (q : V → Int) (R : List (ParametricRow V n))
    (f : ParametricRow V n → List (ParametricRow V k))
    (g : Inequality n → List (Inequality k))
    (h : ∀ r, (f r).map (ParametricRow.atPoint q)=g (ParametricRow.atPoint q r)) :
    (R.flatMap f).map (ParametricRow.atPoint q)=(R.map (ParametricRow.atPoint q)).flatMap g := by
  induction R with
  | nil => rfl
  | cons r R ih => simp only [List.flatMap_cons,List.map_append,List.map_cons,h,ih]

theorem projectParametric_atPoint (q : V → Int) (R : List (ParametricRow V (n+1))) :
    (projectParametric R).map (ParametricRow.atPoint q)=
      projectRows (R.map (ParametricRow.atPoint q)) := by
  unfold projectParametric projectRows
  rw [List.map_append,← atPoint_filter q (fun x => decide (x=0)),
    ← atPoint_filter q (fun x => decide (0<x)),← atPoint_filter q (fun x => decide (x<0))]
  congr 1
  · simp only [List.map_map]
    rfl
  · apply atPoint_flatMap
    intro r
    simp only [List.map_map]
    rfl

private theorem feasible_projectRows {n : ℕ} (R : List (Inequality (n+1))) :
    RationalFeasible (n+1) R → RationalFeasible n (projectRows R) := by
  rintro ⟨d,hd,x,trueAt⟩
  refine ⟨d,hd,fun j => x j.succ,fun r hr => ?_⟩
  rcases List.mem_append.mp hr with zero | pair
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp zero
    obtain ⟨mem,z⟩ := List.mem_filter.mp hl
    have h := trueAt l mem
    simpa [linearForm,tailRow,of_decide_eq_true z] using h
  · obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp pair
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    obtain ⟨lm,lp⟩ := List.mem_filter.mp hl
    obtain ⟨um,un⟩ := List.mem_filter.mp hu
    have lo : 0≤l.coeff 0 := (of_decide_eq_true lp : 0<l.coeff 0).le
    have up : 0≤ -u.coeff 0 := by
      have h : u.coeff 0<0 := of_decide_eq_true un
      omega
    have a := Int.mul_le_mul_of_nonneg_left (trueAt l lm) up
    have b := Int.mul_le_mul_of_nonneg_left (trueAt u um) lo
    have h := Int.add_le_add a b
    simp only [linearForm,combineRows,combineForm] at h ⊢
    nlinarith only [h]

def remainingWalls : (n : ℕ) → List (ParametricRow V n) → RationalCone V
  | 0, R => R.map (fun r => negFunctional r.rhs)
  | n+1, R => remainingWalls n (projectParametric R)

/-- Projection leaves finitely many homogeneous inequalities and
retains exactly the points that admit a rational witness. -/
theorem remainingWalls_iff (n : ℕ) (R : List (ParametricRow V n)) (q : V → Int) :
    ConeInside (remainingWalls n R) q ↔
      RationalFeasible n (R.map (ParametricRow.atPoint q)) := by
  induction n with
  | zero =>
    constructor
    · intro h
      refine ⟨1,by omega,Fin.elim0,?_⟩
      rintro _ hr
      obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hr
      have ge := h (negFunctional r.rhs) (List.mem_map.mpr ⟨r,hm,rfl⟩)
      change r.rhs.apply q * 1 ≤ 0
      simpa [negFunctional,linearCombination] using ge
    · rintro ⟨d,hd,x,solved⟩ _ hw
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
      have le := solved _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
      change r.rhs.apply q*d≤0 at le
      have nr : r.rhs.apply q≤0 := by
        by_contra! h
        exact (not_lt_of_ge le) (Int.mul_pos h hd)
      simpa [negFunctional,linearCombination] using nr
  | succ n ih =>
    rw [remainingWalls,ih,projectParametric_atPoint]
    exact ⟨lift_system _,feasible_projectRows _⟩

private def unitRow (i : Fin n) : Fin n → Int := fun j => if j=i then 1 else 0

private theorem unitForm (i : Fin n) (v : Fin n → Int) : linearForm n (unitRow i) v=v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · have z (a : Fin n → Int) : linearForm n (fun _ => 0) a=0 := by
        induction n with
        | zero => rfl
        | succ n ih => simp [linearForm,ih]
      simp [linearForm,unitRow,z]
    · simpa [linearForm,unitRow] using ih i (fun j => v j.succ)

private theorem negateForm (a v : Fin n → Int) :
    linearForm n (fun j => -a j) v= - linearForm n a v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [linearForm,ih,Int.neg_add]

private theorem listForm (L : List E) (C : E → Nat → Int) (w : E → Int) (j : ℕ) :
    linearForm L.length (fun i => C (L.get i) j) (fun i => w (L.get i))=evaluation L C w j := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    change C e j*w e+linearForm L.length (fun i => C (L.get i) j) (fun i => w (L.get i)) =
      w e*C e j+evaluation L C w j
    rw [ih,Int.mul_comm (C e j)]

noncomputable def coefficientsOn (L : List E) (x : Fin L.length → Int) (e : E) : Int :=
  if h : ∃ i, L.get i=e then x h.choose else 0

private theorem coefficientsOn_get (L : List E) (hn : L.Nodup)
    (x : Fin L.length → Int) (i : Fin L.length) :
    coefficientsOn L x (L.get i)=x i := by
  have h : ∃ j, L.get j=L.get i := ⟨i,rfl⟩
  rw [coefficientsOn,dif_pos h,(List.get_inj_iff hn).mp h.choose_spec]

def columnRows (L : List E) (C : E → Nat → Int) (d : ℕ) :
    List (ParametricRow Nat L.length) :=
  ((List.finRange L.length).map fun i => ⟨unitRow i,zeroFunctional Nat⟩) ++
    (List.range d).flatMap fun j =>
      [⟨fun i => C (L.get i) j,evalFunctional j⟩,
       ⟨fun i => -C (L.get i) j,negFunctional (evalFunctional j)⟩]

def columnWalls (L : List E) (C : E → Nat → Int) (d : ℕ) : RationalCone Nat :=
  remainingWalls L.length (columnRows L C d)

def FiniteCoordinates (d : ℕ) (q : Nat → Int) : Prop := ∀ k≥d, q k=0

theorem evaluation_finiteCoordinates (L : List E) (C : E → Nat → Int) (d : ℕ)
    (col : ∀ e∈L, FiniteCoordinates d (C e)) (w : E → Int) :
    FiniteCoordinates d (evaluation L C w) := by
  intro j hj
  unfold evaluation
  have ver (e : E) (he : e∈L) : w e*C e j=0 := by rw [col e he j hj,Int.mul_zero]
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp [ver e List.mem_cons_self,ih (fun a ha => col a (List.mem_cons_of_mem _ ha))
      (fun a ha => ver a (List.mem_cons_of_mem _ ha))]

/-- A finitely supported homogeneous column cone has an exact
finite wall description within its ambient coordinate space. -/
theorem columnWalls_iff (L : List E) (C : E → Nat → Int) (d : ℕ)
    (hn : L.Nodup) (col : ∀ e∈L, FiniteCoordinates d (C e))
    (q : Nat → Int) (qFin : FiniteCoordinates d q) :
    ConeInside (columnWalls L C d) q ↔ PositiveCone L C L q := by
  rw [columnWalls,remainingWalls_iff]
  let R := columnRows L C d
  let lower (i : Fin L.length) : ParametricRow Nat L.length := ⟨unitRow i,zeroFunctional Nat⟩
  let plus (j : Nat) : ParametricRow Nat L.length := ⟨fun i => C (L.get i) j,evalFunctional j⟩
  let minus (j : Nat) : ParametricRow Nat L.length :=
    ⟨fun i => -C (L.get i) j,negFunctional (evalFunctional j)⟩
  have lowerMem (i : Fin L.length) : lower i∈R :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,by simp,rfl⟩))
  have eqMem (j : Nat) (hj : j<d) : plus j∈R ∧ minus j∈R := by
    constructor <;> apply List.mem_append.mpr <;> right <;> apply List.mem_flatMap.mpr <;>
      exact ⟨j,List.mem_range.mpr hj,by simp [plus,minus]⟩
  constructor
  · rintro ⟨a,ap,x,solved⟩
    let w := coefficientsOn L x
    have get (i : Fin L.length) : w (L.get i)=x i := coefficientsOn_get L hn x i
    have nx (i : Fin L.length) : 0≤x i := by
      have h := solved _ (List.mem_map.mpr ⟨lower i,lowerMem i,rfl⟩)
      simpa [lower,ParametricRow.atPoint,zeroFunctional,unitForm] using h
    have eq (j : Nat) (hj : j<d) : evaluation L C w j=a*q j := by
      have l := solved _ (List.mem_map.mpr ⟨plus j,(eqMem j hj).1,rfl⟩)
      have u := solved _ (List.mem_map.mpr ⟨minus j,(eqMem j hj).2,rfl⟩)
      change q j*a≤linearForm L.length (fun i => C (L.get i) j) x at l
      change ((-1)*q j+0*0)*a≤linearForm L.length (fun i => -C (L.get i) j) x at u
      rw [negateForm] at u
      have form := listForm L C w j
      simp only [get] at form
      rw [← form]
      linarith only [l,u]
    refine ⟨a,w,ap,?_ ,?_ ,?_⟩
    · intro e he
      have no : ¬∃ i, L.get i=e := fun ⟨i,eq⟩ => he (eq ▸ List.get_mem L i)
      simp [w,coefficientsOn,no]
    · intro e
      unfold w coefficientsOn
      split
      · exact nx _
      · exact le_rfl
    · intro j
      by_cases hj : j<d
      · exact eq j hj
      · rw [evaluation_finiteCoordinates L C d col w j (by omega),qFin j (by omega),Int.mul_zero]
  · rintro ⟨a,w,ap,_,wn,we⟩
    refine ⟨a,ap,fun i => w (L.get i),?_⟩
    rintro _ hr
    obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hm with lo | pair
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp lo
      simpa [ParametricRow.atPoint,zeroFunctional,unitForm] using wn (L.get i)
    · obtain ⟨j,hj,loc⟩ := List.mem_flatMap.mp pair
      rcases List.mem_cons.mp loc with rfl | neg
      · change q j*a≤linearForm L.length (fun i => C (L.get i) j) (fun i => w (L.get i))
        rw [listForm,we,Int.mul_comm]
      · have rh : r=minus j := List.mem_singleton.mp neg
        subst r
        change ((-1)*q j+0*0)*a≤
          linearForm L.length (fun i => -C (L.get i) j) (fun i => w (L.get i))
        rw [negateForm,listForm,we]
        linarith

end Papers.RationalLift
