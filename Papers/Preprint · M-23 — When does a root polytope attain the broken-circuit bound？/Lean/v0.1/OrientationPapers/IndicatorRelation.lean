import OrientationPapers.DeterminantDependence

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.OrientedMinors

variable {E : Type} [DecidableEq E]

/-- A zero coefficient in the unique relation represents a coloop
of the circuit extension. Its deletion contains no generic point. -/
theorem zero_relation_deletion (labels : List E) (C : E → Nat → Int) (q : Nat → Int)
    (w : E → Int) (null : ∀ k, evaluation labels C w k=0)
    (ws : Supported labels w) (positive : ∃ i, 0 < w i)
    (generic : FiberGeneric labels C q)
    (i : E) (hi : i ∈ labels) (zero : w i=0) :
    ¬ DeletionContains labels C q i := by
  rintro ⟨d,x,fx,xi⟩
  let rest := labels.filter fun j => decide (j≠i)
  have xrest : Supported rest x := by
    intro j hj
    by_cases eq : j=i
    · subst j
      exact xi
    · exact fx.2.1 j (fun h => hj (List.mem_filter.mpr ⟨h,by simp [eq]⟩))
  have wrest : Supported rest w := by
    intro j hj
    by_cases eq : j=i
    · subst j
      exact zero
    · exact ws j (fun h => hj (List.mem_filter.mpr ⟨h,by simp [eq]⟩))
  have reduce (v : E → Int) (hh : v i=0) (k : Nat) :
      evaluation rest C v k = evaluation labels C v k := by
    have general (xs : List E) :
        evaluation (xs.filter fun j => decide (j≠i)) C v k = evaluation xs C v k := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        by_cases e : a=i
        · subst a
          simp [List.filter_cons,evaluation,hh,ih]
        · simp [List.filter_cons,evaluation,e,ih]
    exact general labels
  have fiber : InFiber rest C q d x :=
    ⟨fx.1,xrest,fx.2.2.1,fun k => (reduce x xi k).trans (fx.2.2.2 k)⟩
  obtain ⟨j,hj,wp,e,y,fy,yj⟩ := fiber_endpoint rest C q w
    (fun k => (reduce w zero k).trans (null k)) wrest x d fiber positive
  have yl : InFiber labels C q e y :=
    ⟨fy.1,fun k hk => fy.2.1 k (fun h => hk (List.mem_filter.mp h).1),fy.2.2.1,
      fun k => (reduce y (fy.2.1 i (by simp [rest])) k).symm.trans (fy.2.2.2 k)⟩
  have eq := generic e y yl i hi j (List.mem_filter.mp hj).1 (fy.2.1 i (by simp [rest])) yj
  exact (Int.ne_of_gt wp) (eq ▸ zero)

def orientationSign (x : Int) : Int :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private theorem orientationSign_neg (x : Int) : orientationSign (-x) = -orientationSign x := by
  unfold orientationSign
  by_cases hp : 0 < x
  · simp [hp,show ¬ 0 < -x by omega,show -x < 0 by omega]
  · by_cases hn : x < 0
    · simp [hp,hn,show 0 < -x by omega]
    · have z : x=0 := by omega
      simp [z]

private theorem same_orientation {a x y : Int} (a0 : 0 < a) (h : a*x=a*y) : x=y := by
  have h' : a*(x-y)=0 := by rw [Int.mul_sub,h,Int.sub_self]
  have eq := (Int.mul_eq_zero.mp h').resolve_left (Int.ne_of_gt a0)
  omega

private theorem orientationSign_product (a x : Int) :
    orientationSign (a*x) = orientationSign a*orientationSign x := by
  by_cases h : 0 < a
  · by_cases hx : 0 < x
    · simp [orientationSign,h,hx,Int.mul_pos h hx]
    · by_cases hn : x < 0
      · have neg := Int.mul_neg_of_pos_of_neg h hn
        simp [orientationSign,h,hx,hn,neg,show ¬ 0 < a*x by omega]
      · have z : x=0 := by omega
        simp [orientationSign,z,h]
  · by_cases hn : a < 0
    · have pos : 0 < -a := by omega
      have p : orientationSign ((-a)*x)=orientationSign x := by
        by_cases hp : 0 < x
        · simp [orientationSign,hp,Int.mul_pos pos hp]
        · by_cases hm : x < 0
          · have neg := Int.mul_neg_of_pos_of_neg pos hm
            simp [orientationSign,hp,hm,neg,show ¬ 0 < (-a)*x by omega]
          · have z : x=0 := by omega
            simp [orientationSign,z]
      rw [Int.neg_mul,orientationSign_neg] at p
      simp only [orientationSign,if_neg h,if_pos hn,Int.neg_one_mul]
      omega
    · have z : a=0 := by omega
      simp [orientationSign,z]

private theorem sign_squared (a : Int) (nz : a≠0) :
    orientationSign a*orientationSign a=1 := by
  unfold orientationSign
  by_cases pos : 0 < a
  · simp [pos]
  · simp [pos,show a<0 by omega]

theorem proportional_orientation (a b : Int) (an : a≠0) (bn : b≠0) (v w : E → Int)
    (eq : ∀ i, a*v i=b*w i) :
    ∃ σ : Int, σ*σ=1 ∧ ∀ i, orientationSign (v i)=σ*orientationSign (w i) := by
  refine ⟨orientationSign a*orientationSign b, ?_,?_⟩
  · rw [show (orientationSign a*orientationSign b)*(orientationSign a*orientationSign b) =
      (orientationSign a*orientationSign a)*(orientationSign b*orientationSign b) by ac_rfl,
      sign_squared a an,sign_squared b bn]
    rfl
  · intro i
    have hc := congrArg orientationSign (eq i)
    simp only [orientationSign_product] at hc
    calc
      orientationSign (v i) =
          orientationSign a*(orientationSign a*orientationSign (v i)) := by
        rw [← Int.mul_assoc,sign_squared a an,Int.one_mul]
      _ = _ := by rw [hc,Int.mul_assoc]

/-- The indicator of the oriented boundary of a circuit extension
vanishes away from its lower-rank walls. In particular the wedges
with extra labels, whose cofactor indices may carry zeros, satisfy
the same identity. -/
theorem oriented_circuit_relation (labels : List E) (C : E → Nat → Int)
    (q : Nat → Int) (nd : labels.Nodup) (w v : E → Int)
    (null : ∀ k, evaluation labels C w k=0) (ws : Supported labels w)
    (positive : ∃ i, 0 < w i) (negative : ∃ i, w i<0)
    (generic : FiberGeneric labels C q)
    (rankOne : ∀ u, Supported labels u → (∀ k, evaluation labels C u k=0) →
      ∀ i ∈ labels, ∀ j ∈ labels, w i*u j=w j*u i)
    (a b : Int) (an : a≠0) (bn : b≠0) (eq : ∀ i, a*v i=b*w i) :
    (labels.map fun i => if DeletionContains labels C q i then orientationSign (v i) else 0).sum=0 := by
  classical
  obtain ⟨σ,_,sign⟩ := proportional_orientation a b an bn v w eq
  let f (i : E) := (if DeletionContains labels C q i ∧ 0 < w i then (1 : Int) else 0) -
    (if DeletionContains labels C q i ∧ w i<0 then (1 : Int) else 0)
  have hsum : (labels.map f).sum=0 :=
    circuit_signed_indicator_sum labels C q nd w null ws positive negative generic rankOne
  have same (i : E) :
      (if DeletionContains labels C q i then orientationSign (v i) else 0) = σ*f i := by
    by_cases hi : DeletionContains labels C q i
    · rw [if_pos hi,sign]
      unfold f orientationSign
      by_cases pos : 0 < w i
      · simp [hi,pos,show ¬ w i<0 by omega]
      · by_cases neg : w i<0
        · simp [hi,pos,neg]
        · simp [hi,pos,neg]
    · simp [hi,f]
  simp only [same]
  have sumScale (L : List E) : (L.map fun i => σ*f i).sum=σ*(L.map f).sum := by
    induction L with
    | nil => simp
    | cons a as ih => simp [ih,Int.mul_add]
  rw [sumScale,hsum,Int.mul_zero]

/-- Instantiation by the signed maximal minors in an oriented
coordinate restriction of the span. -/
theorem determinant_indicator_relation (labels : List E) (C : E → Nat → Int) (rows : List Nat)
    (q : Nat → Int) (nd : labels.Nodup) (w : E → Int)
    (null : ∀ k, evaluation labels C w k=0) (ws : Supported labels w)
    (positive : ∃ i, 0 < w i) (negative : ∃ i, w i<0)
    (generic : FiberGeneric labels C q)
    (rankOne : ∀ u, Supported labels u → (∀ k, evaluation labels C u k=0) →
      ∀ i ∈ labels, ∀ j ∈ labels, w i*u j=w j*u i)
    (covers : ∀ u, (∀ k ∈ rows, evaluation labels C u k=0) → ∀ k, evaluation labels C u k=0) :
    (labels.map fun i => if DeletionContains labels C q i then
      orientationSign (cofactor labels (determinant (rows.map fun k a => C a k)) i) else 0).sum=0 := by
  classical
  let v := cofactor labels (determinant (rows.map fun k a => C a k))
  have vs : Supported labels v := cofactor_supported _ _
  have vn : ∀ k, evaluation labels C v k=0 :=
    covers v (signed_minors_kernel C rows labels nd)
  by_cases hz : ∀ i, v i=0
  · have zero (l : List E) :
        (l.map fun i => if DeletionContains labels C q i then orientationSign (v i) else 0).sum=0 := by
      induction l with
      | nil => rfl
      | cons a as ih => simp [hz,orientationSign,ih]
    exact zero labels
  · obtain ⟨i,ni⟩ := Classical.not_forall.mp hz
    have hi : i∈labels := by by_contra h; exact ni (vs i h)
    obtain ⟨j,hj⟩ := positive
    have jl : j∈labels := by by_contra h; exact Int.ne_of_gt hj (ws j h)
    have vj : v j≠0 := by
      intro h
      have eq := rankOne v vs vn j jl i hi
      rw [h,Int.mul_zero] at eq
      exact ni ((Int.mul_eq_zero.mp eq).resolve_left (Int.ne_of_gt hj))
    apply oriented_circuit_relation labels C q nd w v null ws positive negative generic rankOne
      (w j) (v j) (Int.ne_of_gt hj) vj
    intro k
    by_cases hk : k∈labels
    · exact (rankOne v vs vn j jl k hk).trans (Int.mul_comm _ _)
    · simp [vs k hk,ws k hk]

/-- Generic cancellation requires no separate rank-one hypothesis:
either every cofactor is zero or a nonzero cofactor determines the
kernel of the selected rows. -/
theorem determinant_indicator_full (labels : List E) (C : E → Nat → Int)
    (rows : List Nat) (q : Nat → Int) (nd : labels.Nodup) (w : E → Int)
    (null : ∀ k, evaluation labels C w k=0) (ws : Supported labels w)
    (positive : ∃ i, 0 < w i) (negative : ∃ i, w i<0)
    (generic : FiberGeneric labels C q)
    (covers : ∀ u, (∀ k∈rows, evaluation labels C u k=0) → ∀ k, evaluation labels C u k=0) :
    (labels.map fun i => if DeletionContains labels C q i then
      orientationSign (cofactor labels (determinant (rows.map fun k a => C a k)) i) else 0).sum=0 := by
  classical
  let v := cofactor labels (determinant (rows.map fun k a => C a k))
  by_cases h : ∃ a∈labels, v a≠0
  · obtain ⟨a,ha,hn⟩ := h
    apply determinant_indicator_relation labels C rows q nd w null ws positive negative generic _ covers
    intro u us un i _ j _
    exact maximal_minor_unique_relation labels C rows nd a ha hn w ws (fun k _ => null k)
      u us (fun k _ => un k) i j
  · have zero (i : E) (hi : i∈labels) : v i=0 := by
      by_contra hh
      exact h ⟨i,hi,hh⟩
    have terms : (labels.map fun i => if DeletionContains labels C q i then orientationSign (v i) else 0) =
        labels.map fun _ => (0 : Int) := by
      apply List.map_congr_left
      intro i hi
      simp [zero i hi,orientationSign]
    change (labels.map fun i => if DeletionContains labels C q i then orientationSign (v i) else 0).sum=0
    rw [terms]
    induction labels with
    | nil => rfl
    | cons a tail ih => simp [ih]

end Papers.ConeIndicators
