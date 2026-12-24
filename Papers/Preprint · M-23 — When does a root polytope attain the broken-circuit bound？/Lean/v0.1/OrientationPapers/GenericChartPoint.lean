import OrientationPapers.GenericChartWalls

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.GenericFanPoints

variable {E : Type} [DecidableEq E]

private theorem bracket_second_linear (B : List E) (wall x y : E → Int) (a b : Int) :
    bracket B wall (fun j => a*x j-b*y j)=a*bracket B wall x-b*bracket B wall y := by
  induction B with
  | nil => simp [bracket]
  | cons j B ih =>
    simp only [bracket,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Int.mul_sub,Int.mul_add,Int.mul_add]
    have h₀ : wall j*(a*x j)=a*(wall j*x j) := by ac_rfl
    have h₁ : wall j*(b*y j)=b*(wall j*y j) := by ac_rfl
    omega

private theorem bracket_congr_second (B : List E) (wall x y : E → Int)
    (same : ∀ j∈B, x j=y j) : bracket B wall x=bracket B wall y := by
  unfold bracket
  exact congrArg List.sum (List.map_congr_left fun i hi => by rw [same i hi])

private def VanishesOnChart (C : E → Nat → Int) (B : List E) (wall : E → Int)
    (q : Nat → Int) : Prop :=
  ∃ d : Int, d≠0 ∧ ∃ x, Supported B x ∧ bracket B wall x=0 ∧
    ∀ k, evaluation B C x k=d*q k

private theorem wall_zero (C : E → Nat → Int) (B : List E) (wall : E → Int) :
    VanishesOnChart C B wall (fun _ => 0) := by
  refine ⟨1,by decide,fun _ => 0,fun _ _ => rfl,?_ ,?_⟩
  · induction B <;> simp_all [bracket]
  · intro k
    induction B <;> simp_all [evaluation]

private theorem wall_combine (C : E → Nat → Int) (B : List E) (wall : E → Int)
    {q r : Nat → Int} (a b : Int) (q0 : VanishesOnChart C B wall q) (r0 : VanishesOnChart C B wall r) :
    VanishesOnChart C B wall (fun k => a*q k-b*r k) := by
  obtain ⟨d,d0,x,xs,x0,xq⟩ := q0
  obtain ⟨e,e0,y,ys,y0,yr⟩ := r0
  refine ⟨d*e,Int.mul_ne_zero d0 e0,fun j => (a*e)*x j-(b*d)*y j,?_ ,?_ ,?_⟩
  · intro j hj
    simp [xs j hj,ys j hj]
  · rw [bracket_second_linear,x0,y0,Int.mul_zero,Int.mul_zero,Int.sub_zero]
  · intro k
    rw [evaluation_combine,xq,yr,Int.mul_sub]
    congr 1 <;> ac_rfl

private theorem wall_multiple (C : E → Nat → Int) (B : List E) (wall : E → Int)
    {q : Nat → Int} (a : Int) (a0 : a≠0) (h : VanishesOnChart C B wall (fun k => a*q k)) :
    VanishesOnChart C B wall q := by
  obtain ⟨d,d0,x,xs,x0,eq⟩ := h
  exact ⟨d*a,Int.mul_ne_zero d0 a0,x,xs,x0,fun k => by rw [eq k,Int.mul_assoc]⟩

private theorem wall_evaluation (C : E → Nat → Int) (B : List E) (wall : E → Int)
    (T : List E) (v : E → Int) (van : ∀ j∈T, VanishesOnChart C B wall (C j)) :
    VanishesOnChart C B wall (evaluation T C v) := by
  induction T with
  | nil => exact wall_zero C B wall
  | cons j T ih =>
    have h := wall_combine C B wall (v j) (-1) (van j List.mem_cons_self)
      (ih (fun i hi => van i (List.mem_cons_of_mem _ hi)))
    simpa only [Int.neg_one_mul,Int.sub_neg_eq_add] using h

private theorem wall_on_every_representation (C : E → Nat → Int) (B : List E) (wall : E → Int)
    (ind : Independent B C B) (x : E → Int) (xs : Supported B x)
    (zero : VanishesOnChart C B wall (evaluation B C x)) : bracket B wall x=0 := by
  obtain ⟨d,d0,y,ys,yr,eq⟩ := zero
  let diff (j : E) := 1*y j-d*x j
  have v : Supported B diff := by intro j hj; simp [diff,ys j hj,xs j hj]
  have l (k : Nat) : evaluation B C diff k=0 := by
    rw [evaluation_combine,eq,Int.one_mul,Int.sub_self]
  have all := ind diff v l
  have same (j : E) (hj : j∈B) : y j=d*x j := by have := all j; simpa [diff,Int.one_mul,Int.sub_eq_zero] using this
  have e := bracket_congr_second B wall y (fun j => d*x j) same
  have linear : bracket B wall (fun j => d*x j)=d*bracket B wall x := by
    have proof := bracket_second_linear B wall x x d 0
    simpa only [Int.zero_mul,Int.sub_zero] using proof
  rw [yr,linear] at e
  exact (Int.mul_eq_zero.mp e.symm).resolve_left d0

/-- A smaller list of columns in a chart is contained in a proper
rational hyperplane of that chart. The wall is nonzero on the
basis coefficients and is derived from cleared coordinates. -/
theorem proper_span_wall (C : E → Nat → Int) (B T : List E) (nd : B.Nodup)
    (ind : Independent B C B) (smaller : T.length<B.length)
    (inside : ∀ j∈T, InRationalSpan C B (C j)) :
    ∃ wall : E → Int, (∃ i∈B, wall i≠0) ∧
      ∀ x, Supported B x → InRationalSpan C T (evaluation B C x) → bracket B wall x=0 := by
  classical
  let rep (j : {j : E // j∈T}) := inside j.val j.property
  let equations : List {j : E // j∈T} := T.attach
  let matrix (i : E) (j : {j : E // j∈T}) := (rep j).choose_spec.2.choose i
  obtain ⟨wall,_,nz,all⟩ := fewer_equations_have_kernel B equations matrix nd (by simpa [equations] using smaller)
  refine ⟨wall,nz,?_⟩
  rintro x xs ⟨d,d0,v,vs,eq⟩
  apply wall_on_every_representation C B wall ind x xs
  apply wall_multiple C B wall d d0
  rw [← funext eq]
  apply wall_evaluation C B wall T v
  intro j hj
  let j' : {j : E // j∈T} := ⟨j,hj⟩
  obtain ⟨supported,repr⟩ := (rep j').choose_spec.2.choose_spec
  refine ⟨(rep j').choose,(rep j').choose_spec.1,(rep j').choose_spec.2.choose,supported,?_ ,repr⟩
  exact all j' (by simp [equations,j'])

private theorem positive_bracket_avoid (B : List E) (nd : B.Nodup) (walls : List (E → Int))
    (active : ∀ w∈walls, ∃ i∈B, w i≠0) :
    ∃ x : E → Int, Supported B x ∧ (∀ i∈B, 0<x i) ∧ ∀ w∈walls, bracket B w x≠0 := by
  classical
  let pull (w : E → Int) (j : Fin B.length) := w (B.get j)
  have activePull (w : Fin B.length → Int) (hw : w∈walls.map pull) : ∃ j, w j≠0 := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,hi,hn⟩ := active f hf
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
    exact ⟨j,hn⟩
  obtain ⟨u,up,avoid⟩ := positive_avoids_linear B.length (walls.map pull) activePull
  let x (i : E) := if h : i∈B then u (Classical.choose (List.mem_iff_get.mp h)) else 0
  have get (j : Fin B.length) : x (B.get j)=u j := by
    have m : B.get j∈B := List.mem_iff_get.mpr ⟨j,rfl⟩
    rw [show x (B.get j)=u (Classical.choose (List.mem_iff_get.mp m)) from dif_pos m]
    congr 1
    have h := Classical.choose_spec (List.mem_iff_get.mp m)
    first | exact (List.get_inj_iff nd).mp h | exact List.get_injective nd h | exact?
  refine ⟨x,?_ ,?_ ,?_⟩
  · intro i hi; simp [x,hi]
  · intro i hi
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
    rw [get]
    exact up j
  · intro w hw
    have e := avoid (pull w) (List.mem_map.mpr ⟨w,hw,rfl⟩)
    have f : u=(fun j => x (B.get j)) := funext (fun j => (get j).symm)
    rw [f,Papers.GraphSupportRule.linearForm_get] at e
    exact e

/-- Choose a positive integral combination of the chart columns
outside any given finite collection of smaller rational spans. -/
theorem generic_positive_in_chart (C : E → Nat → Int) (B : List E) (nd : B.Nodup)
    (ind : Independent B C B) (shortWords : List (List E))
    (short : ∀ T∈shortWords, T.length<B.length ∧ ∀ j∈T, InRationalSpan C B (C j)) :
    ∃ x : E → Int, Supported B x ∧ (∀ i∈B, 0<x i) ∧
      ∀ T∈shortWords, ¬ InRationalSpan C T (evaluation B C x) := by
  classical
  have perWord (T : {T : List E // T∈shortWords}) :=
    proper_span_wall C B T.val nd ind (short _ T.property).1 (short _ T.property).2
  let wall (T : {T : List E // T∈shortWords}) := (perWord T).choose
  let walls := shortWords.attach.map wall
  have active (w : E → Int) (hw : w∈walls) : ∃ i∈B, w i≠0 := by
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hw
    exact (perWord T).choose_spec.1
  obtain ⟨x,xs,xp,avoid⟩ := positive_bracket_avoid B nd walls active
  refine ⟨x,xs,xp,?_⟩
  intro T hT q
  let t : {T : List E // T∈shortWords} := ⟨T,hT⟩
  exact avoid (wall t) (List.mem_map.mpr ⟨t,by simp,rfl⟩)
    ((perWord t).choose_spec.2 x xs q)

end Papers.ConeIndicators
