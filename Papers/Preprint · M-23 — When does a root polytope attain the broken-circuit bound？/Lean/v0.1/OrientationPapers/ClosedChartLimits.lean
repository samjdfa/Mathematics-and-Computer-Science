import OrientationPapers.SquareChartSolve

namespace Papers.ConeIndicators

open Papers.RadonSupport

variable {E : Type} [DecidableEq E]

def chartApproach (t : Int) (x y : Nat → Int) : Nat → Int := fun k => t*x k+y k

/-- A cleared signed representation of a point in an independent
cone is nonnegative whenever the point also has a nonnegative
representation. This uses only uniqueness of the coefficients. -/
theorem signed_representation_nonnegative (C : E → Nat → Int) (U : List E)
    (ind : Independent U C U) (q : Nat → Int) (d : Int) (d0 : 0<d)
    (v : E → Int) (vs : Supported U v) (eq : ∀ k, evaluation U C v k=d*q k)
    (inside : InGeneratedCone C q U) : ∀ i, 0≤v i := by
  obtain ⟨e,w,h⟩ := inside
  let x (i : E) := e*v i-d*w i
  have xs : Supported U x := by intro i hi; simp [x,vs i hi,h.2.1 i hi]
  have xn (k : Nat) : evaluation U C x k=0 := by
    rw [evaluation_combine,eq,h.2.2.2]
    ac_rfl
  intro i
  have same := Int.sub_eq_zero.mp (ind x xs xn i)
  have ge : 0≤d*w i := Int.mul_nonneg d0.le (h.2.2.1 i)
  by_contra! neg
  have lo := Int.mul_neg_of_pos_of_neg h.1 neg
  omega

private theorem normalize_signed_span (C : E → Nat → Int) (U : List E) (q : Nat → Int)
    (h : InRationalSpan C U q) : ∃ d : Int, 0<d ∧ ∃ v, Supported U v ∧
      ∀ k, evaluation U C v k=d*q k := by
  obtain ⟨d,nz,v,vs,eq⟩ := h
  by_cases pos : 0<d
  · exact ⟨d,pos,v,vs,eq⟩
  · refine ⟨-d,by omega,fun j => -v j,fun j hj => by simp [vs j hj],?_⟩
    intro k
    simpa only [Int.neg_one_mul,Int.neg_mul] using (scale_evaluation U C (-1) v k).trans
      (show (-1 : Int)*evaluation U C v k=(-1)*d*q k by rw [eq k,Int.mul_assoc])

/-- In a chart, a rational line approaching a point outside a
closed basis cone eventually stays outside. A negative coefficient
of the limiting point remains negative after adding the bounded
contribution of the fixed direction. -/
theorem outside_cone_eventually (C : E → Nat → Int) (U : List E)
    (ind : Independent U C U) (x y : Nat → Int)
    (xS : InRationalSpan C U x) (yS : InRationalSpan C U y)
    (outside : ¬ InGeneratedCone C x U) :
    ∃ M : ℕ, ∀ t : ℕ, M≤t → ¬ InGeneratedCone C (chartApproach t x y) U := by
  classical
  obtain ⟨a,a0,v,vs,vx⟩ := normalize_signed_span C U x xS
  obtain ⟨b,b0,w,ws,wy⟩ := normalize_signed_span C U y yS
  obtain ⟨i,neg⟩ : ∃ i, v i<0 := by
    by_contra! nonneg
    exact outside ⟨a,v,a0,vs,nonneg,vx⟩
  refine ⟨(a*w i).natAbs+1,?_⟩
  intro t large inCone
  let u (j : E) := (t*b)*v j+a*w j
  have us : Supported U u := by intro j hj; simp [u,vs j hj,ws j hj]
  have eq (k : Nat) : evaluation U C u k=(a*b)*chartApproach t x y k := by
    have h := evaluation_combine U C v w ((t : Int)*b) (-a) k
    simp only [Int.neg_mul,Int.sub_neg_eq_add] at h
    change evaluation U C u k=_ at h
    rw [h,vx,wy,chartApproach,Int.mul_add]
    congr 1 <;> ac_rfl
  have un := signed_representation_nonnegative C U ind _ (a*b) (Int.mul_pos a0 b0) u us eq inCone i
  have t0 : (0 : Int)≤(t : Int) := by omega
  have one : 1≤b := by omega
  have mt := Int.mul_le_mul_of_nonneg_left one t0
  rw [Int.mul_one] at mt
  have bT : 0≤(t : Int)*b := Int.mul_nonneg t0 b0.le
  have vn : v i≤ -1 := by omega
  have cap := Int.mul_le_mul_of_nonneg_left vn bT
  rw [Int.mul_neg,Int.mul_one] at cap
  have abs : a*w i≤((a*w i).natAbs : Int) := by omega
  have tBig : ((a*w i).natAbs : Int)+1≤(t : Int) := by exact_mod_cast large
  change 0≤(t*b)*v i+a*w i at un
  omega

theorem approach_inside_cone (C : E → Nat → Int) (U : List E) (x y : Nat → Int)
    (hx : InGeneratedCone C x U) (hy : InGeneratedCone C y U) (t : ℕ) :
    InGeneratedCone C (chartApproach t x y) U := by
  obtain ⟨a,v,v0,vs,vn,vx⟩ := hx
  obtain ⟨b,w,w0,ws,wn,wy⟩ := hy
  let u (i : E) := ((t : Int)*b)*v i+a*w i
  have us : Supported U u := by intro i hi; simp [u,vs i hi,ws i hi]
  have nn (i : E) : 0≤u i := Int.add_nonneg
    (Int.mul_nonneg (Int.mul_nonneg (by omega) w0.le) (vn i)) (Int.mul_nonneg v0.le (wn i))
  refine ⟨a*b,u,Int.mul_pos v0 w0,us,nn,?_⟩
  intro k
  have h := evaluation_combine U C v w ((t : Int)*b) (-a) k
  simp only [Int.neg_mul,Int.sub_neg_eq_add] at h
  change evaluation U C u k=_ at h
  rw [h,vx,wy,chartApproach,Int.mul_add]
  congr 1 <;> ac_rfl

/-- Any proper span not containing the seed point can meet its
rational approach line at most once. -/
theorem approach_at_most_one_in_span (C : E → Nat → Int) (U : List E) (x y : Nat → Int)
    (outside : ¬ InRationalSpan C U y) (s t : ℕ)
    (hs : InRationalSpan C U (chartApproach s x y))
    (ht : InRationalSpan C U (chartApproach t x y)) : s=t := by
  by_contra ne
  have diff : (s : Int)-(t : Int)≠0 := by omega
  have combine := span_combine C U ht hs (s : Int) (t : Int)
  have form : (fun k => (s : Int)*chartApproach t x y k-(t : Int)*chartApproach s x y k)=
      (fun k => ((s : Int)-(t : Int))*y k) := by
    funext k
    simp only [chartApproach,Int.mul_add,Int.sub_mul]
    have eq : (s : Int)*((t : Int)*x k)=(t : Int)*((s : Int)*x k) := by ac_rfl
    omega
  rw [form] at combine
  exact outside (span_of_nonzero_multiple C U _ diff combine)

/-- Choosing a sufficiently large integral point on the approach
line avoids a finite list of all lower-rank walls at once. -/
theorem approach_avoids_all (C : E → Nat → Int) (walls : List (List E)) (x y : Nat → Int)
    (outside : ∀ U∈walls, ¬ InRationalSpan C U y) :
    ∃ M : ℕ, ∀ t≥M, ∀ U∈walls, ¬ InRationalSpan C U (chartApproach t x y) := by
  classical
  induction walls with
  | nil => exact ⟨0,by simp⟩
  | cons U walls ih =>
    obtain ⟨m,h⟩ := ih (fun V hv => outside V (List.mem_cons_of_mem _ hv))
    by_cases meets : ∃ t : ℕ, InRationalSpan C U (chartApproach t x y)
    · obtain ⟨s,hs⟩ := meets
      refine ⟨max m (s+1),?_⟩
      intro t ht V hv
      rcases List.mem_cons.mp hv with rfl | tail
      · intro fail
        have same := approach_at_most_one_in_span C U x y (outside U List.mem_cons_self) s t hs fail
        have bound : s+1≤t := (le_max_right _ _).trans ht
        omega
      · exact h t ((le_max_left _ _).trans ht) V tail
    · refine ⟨m,?_⟩
      intro t ht V hv
      rcases List.mem_cons.mp hv with rfl|tail
      · exact fun bad => meets ⟨t,bad⟩
      · exact h t ht V tail

end Papers.ConeIndicators
