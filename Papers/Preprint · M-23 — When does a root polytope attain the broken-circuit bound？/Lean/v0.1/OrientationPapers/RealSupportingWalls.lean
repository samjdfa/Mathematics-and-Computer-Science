import OrientationPapers.RealEmptyTriangulation

namespace Papers.RealRadon

open scoped BigOperators

variable {V : Type} [AddCommGroup V] [Module ℝ V]

structure RealWallRow (V : Type) [AddCommGroup V] [Module ℝ V] (n : ℕ) where
  coefficients : Fin n → ℝ
  rhs : Module.Dual ℝ V

def dot : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0,_,_ => 0
  | n+1,a,x => a 0*x 0+dot n (fun j => a j.succ) (fun j => x j.succ)

theorem dot_linearity (n : ℕ) (a b x : Fin n → ℝ) (s t : ℝ) :
    dot n (fun j => s*a j+t*b j) x=s*dot n a x+t*dot n b x := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp only [dot,ih]; ring

def Feasible (q : V) (R : List (RealWallRow V n)) : Prop :=
  ∃ x : Fin n → ℝ, ∀ r∈R, r.rhs q≤dot n r.coefficients x

def tailRow (r : RealWallRow V (n+1)) : RealWallRow V n :=
  ⟨fun j => r.coefficients j.succ,r.rhs⟩

def pairRow (l u : RealWallRow V (n+1)) : RealWallRow V n :=
  ⟨fun j => (-u.coefficients 0)*l.coefficients j.succ+l.coefficients 0*u.coefficients j.succ,
    (-u.coefficients 0) • l.rhs+l.coefficients 0 • u.rhs⟩

noncomputable def projectWalls (R : List (RealWallRow V (n+1))) : List (RealWallRow V n) :=
  ((R.filter fun r => decide (r.coefficients 0=0)).map tailRow) ++
  (R.filter fun r => decide (0<r.coefficients 0)).flatMap fun l =>
    (R.filter fun r => decide (r.coefficients 0<0)).map (pairRow l)

private theorem some_between (L U : List ℝ) (compatible : ∀ l∈L, ∀ u∈U, l≤u) :
    ∃ x : ℝ, (∀ l∈L, l≤x) ∧ ∀ u∈U, x≤u := by
  classical
  have maximum (L : List ℝ) (ne : L≠[]) : ∃ x∈L, ∀ y∈L, y≤x := by
    induction L with
    | nil => exact (ne rfl).elim
    | cons a L ih =>
      by_cases empty : L=[]
      · exact ⟨a,List.mem_cons_self,fun y hy => by simpa [empty] using hy⟩
      · obtain ⟨b,hb,high⟩ := ih empty
        by_cases h : a≤b
        · exact ⟨b,List.mem_cons_of_mem _ hb,fun j hj =>
            (List.mem_cons.mp hj).elim (fun e => e.symm ▸ h) (high j)⟩
        · exact ⟨a,List.mem_cons_self,fun j hj =>
            (List.mem_cons.mp hj).elim (fun e => e.symm ▸ le_rfl)
              (fun tail => (high j tail).trans (le_of_not_ge h))⟩
  by_cases none : L=[]
  · subst L
    by_cases empty : U=[]
    · exact ⟨0,by simp,by simp [empty]⟩
    · obtain ⟨a,_,maximal⟩ := maximum (U.map Neg.neg) (by simpa using empty)
      exact ⟨-a,by simp,fun u hu => (neg_le_neg (maximal (-u) (List.mem_map.mpr ⟨u,hu,rfl⟩))).trans_eq (neg_neg _)⟩
  · obtain ⟨a,ha,maximal⟩ := maximum L none
    exact ⟨a,maximal,compatible a ha⟩

/-- Elimination on a real homogeneous system retains exactly the
parameter points for which the removed coordinate can be chosen. -/
theorem projectWalls_correct (q : V) (R : List (RealWallRow V (n+1))) :
    Feasible q (projectWalls R) ↔ Feasible q R := by
  classical
  let tail (r : RealWallRow V (n+1)) (x : Fin n → ℝ) :=
    dot n (fun j => r.coefficients j.succ) x
  have appendZero (r : RealWallRow V (n+1)) (hr : r∈R) (hz : r.coefficients 0=0) :
      tailRow r∈projectWalls R := List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hz⟩,rfl⟩))
  have appendPair (l u : RealWallRow V (n+1)) (hl : l∈R) (hu : u∈R)
      (lp : 0<l.coefficients 0) (un : u.coefficients 0<0) :
      pairRow l u∈projectWalls R := List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true lp⟩,
          List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,decide_eq_true un⟩,rfl⟩⟩))
  constructor
  · rintro ⟨x,h⟩
    let lowerRows := R.filter (fun r => decide (0<r.coefficients 0))
    let upperRows := R.filter (fun r => decide (r.coefficients 0<0))
    let bound (r : RealWallRow V (n+1)) := (r.rhs q-tail r x)/r.coefficients 0
    have pair (l : RealWallRow V (n+1)) (hl : l∈lowerRows)
        (u : RealWallRow V (n+1)) (hu : u∈upperRows) : bound l≤bound u := by
      obtain ⟨left,lp⟩ := List.mem_filter.mp hl
      obtain ⟨right,un⟩ := List.mem_filter.mp hu
      have pos : 0<l.coefficients 0 := of_decide_eq_true lp
      have neg : u.coefficients 0<0 := of_decide_eq_true un
      have ineq := h _ (appendPair l u left right pos neg)
      have z : (-u.coefficients 0)*l.rhs q+l.coefficients 0*u.rhs q≤
          (-u.coefficients 0)*tail l x+l.coefficients 0*tail u x := by
        simpa [pairRow,dot_linearity,tail,smul_eq_mul] using ineq
      have negPos := neg_pos.mpr neg
      rw [bound,bound,show (u.rhs q-tail u x)/u.coefficients 0=
        (tail u x-u.rhs q)/(-u.coefficients 0) by field_simp [ne_of_lt neg]; ring]
      apply (div_le_div_iff₀ pos negPos).mpr
      nlinarith only [z]
    have compatible (l : ℝ) (hl : l∈lowerRows.map bound) (u : ℝ) (hu : u∈upperRows.map bound) : l≤u := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
      exact pair a ha b hb
    obtain ⟨y,lo,hi⟩ := some_between (lowerRows.map bound) (upperRows.map bound) compatible
    refine ⟨Fin.cases y x,?_⟩
    intro r hr
    change r.rhs q≤r.coefficients 0*y+tail r x
    rcases lt_trichotomy (r.coefficients 0) 0 with neg | zero | pos
    · have cap := hi _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true neg⟩,rfl⟩)
      have m := (le_div_iff_of_neg neg).mp cap
      dsimp [bound] at m
      linarith
    · simpa [tailRow,tail,zero] using h _ (appendZero r hr zero)
    · have low := lo _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true pos⟩,rfl⟩)
      have m := (div_le_iff₀ pos).mp low
      dsimp [bound] at m
      linarith
  · rintro ⟨x,h⟩
    let y := fun j : Fin n => x j.succ
    refine ⟨y,?_⟩
    intro r hr
    rcases List.mem_append.mp hr with z | pair
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp z
      obtain ⟨hm,hz⟩ := List.mem_filter.mp ha
      have zero : a.coefficients 0=0 := of_decide_eq_true hz
      simpa [dot,tailRow,y,zero] using h a hm
    · obtain ⟨l,hl,r⟩ := List.mem_flatMap.mp pair
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp r
      obtain ⟨lm,lp⟩ := List.mem_filter.mp hl
      obtain ⟨um,un⟩ := List.mem_filter.mp hu
      have lPos : 0<l.coefficients 0 := of_decide_eq_true lp
      have uNeg : u.coefficients 0<0 := of_decide_eq_true un
      have le := mul_le_mul_of_nonneg_left (h l lm) (neg_nonneg.mpr uNeg.le)
      have ue := mul_le_mul_of_nonneg_left (h u um) lPos.le
      simp only [dot,pairRow,dot_linearity,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at le ue ⊢
      linarith only [le,ue]

noncomputable def realWalls : (n : ℕ) → List (RealWallRow V n) → List (Module.Dual ℝ V)
  | 0,R => R.map fun r => -r.rhs
  | n+1,R => realWalls n (projectWalls R)

theorem realWalls_correct (n : ℕ) (q : V) (R : List (RealWallRow V n)) :
    (∀ f∈realWalls n R, 0≤f q) ↔ Feasible q R := by
  induction n with
  | zero =>
    constructor
    · intro h
      refine ⟨Fin.elim0,fun r hr => ?_⟩
      have le := h (-r.rhs) (List.mem_map.mpr ⟨r,hr,rfl⟩)
      simpa [dot] using le
    · rintro ⟨x,feasible⟩ f hf
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
      simpa [dot] using feasible r hr
  | succ n ih =>
    rw [realWalls,ih]
    exact projectWalls_correct q R

theorem dot_sum (n : ℕ) (a x : Fin n → ℝ) : dot n a x=∑ j, a j*x j := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp [dot,Fin.sum_univ_succ,ih]

private noncomputable def columnRowSystem {d n : ℕ} (C : Fin n → Fin d → ℝ) :
    List (RealWallRow (Fin d → ℝ) n) :=
  ((List.finRange n).map fun i => ⟨fun j => if j=i then 1 else 0,0⟩) ++
    (List.finRange d).flatMap fun i =>
      [⟨fun j => C j i,LinearMap.proj i⟩,⟨fun j => -C j i,-LinearMap.proj i⟩]

/-- Finite real generator cones admit a finite linear wall
description, with no rationality or general-position premise. -/
theorem real_column_walls {d n : ℕ} (C : Fin n → Fin d → ℝ) :
    ∃ walls : List (Module.Dual ℝ (Fin d → ℝ)),
      ∀ q, (∀ f∈walls, 0≤f q) ↔ InCone C Finset.univ q := by
  classical
  let R := columnRowSystem C
  refine ⟨realWalls n R,fun q => ?_⟩
  rw [realWalls_correct]
  constructor
  · rintro ⟨v,h⟩
    have nonneg (i : Fin n) : 0≤v i := by
      let row : RealWallRow (Fin d → ℝ) n := ⟨fun j => if j=i then 1 else 0,0⟩
      have mem : row∈R := List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨i,by simp,rfl⟩))
      simpa [row,dot_sum] using h row mem
    refine ⟨v,⟨Finset.subset_univ _,nonneg⟩,?_⟩
    funext i
    let a : RealWallRow (Fin d → ℝ) n := ⟨fun j => C j i,LinearMap.proj i⟩
    let b : RealWallRow (Fin d → ℝ) n := ⟨fun j => -C j i,-LinearMap.proj i⟩
    have ma : a∈R := List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨i,by simp,by simp [a]⟩))
    have mb : b∈R := List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨i,by simp,by simp [b]⟩))
    have l := h a ma
    have u := h b mb
    simp only [a,b,LinearMap.proj_apply,LinearMap.neg_apply,dot_sum,neg_mul,Finset.sum_neg_distrib] at l u
    change (∑ j, v j • C j) i=q i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_comm (v _)]
    linarith
  · rintro ⟨v,h,eq⟩
    refine ⟨v,fun r hr => ?_⟩
    have image (i : Fin d) : (∑ j, C j i*v j)=q i := by
      have e := congrFun eq i
      simpa [combination,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using e
    rcases List.mem_append.mp hr with first | second
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp first
      simpa [dot_sum] using h.2 j
    · obtain ⟨i,_,loc⟩ := List.mem_flatMap.mp second
      rcases List.mem_cons.mp loc with rfl | last
      · simpa [dot_sum,image]
      · obtain rfl := List.mem_singleton.mp last
        simpa [dot_sum,neg_mul,Finset.sum_neg_distrib,image]

end Papers.RealRadon
