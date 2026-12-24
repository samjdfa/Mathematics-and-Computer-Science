import OrientationPapers.GenericConeCover

namespace Papers.RadonSupport

variable {E : Type} [DecidableEq E]

/-- One stellar subdivision of a simplex by an additional point
in the relative interior of one of its faces. The weights are
positive on the minimal face and zero on the other vertices. -/
theorem stellar_subdivision_cover (labels : List E) (C : E → Nat → Int)
    (nd : labels.Nodup) (S : List E) (p : E) (hp : p ∈ labels) (new : p∉S)
    (w : E → Int) (ws : Supported S w) (wn : ∀ i, 0≤w i)
    (nonzero : ∃ i, 0<w i) (d : Int) (dp : 0<d)
    (represent : ∀ k, evaluation labels C w k=d*C p k)
    (q : Nat → Int) :
    PositiveCone labels C S q ↔
      ∃ i ∈ S, 0<w i ∧ PositiveCone labels C (p::S.filter fun j => decide (j≠i)) q := by
  classical
  constructor
  · rintro ⟨e,x,ep,xs,xn,xe⟩
    let active := S.filter fun i => decide (0<w i)
    have positive (a : E) (ha : a ∈ active) : 0<w a := by
      simpa using (List.mem_filter.mp ha).2
    have activeNonempty : active≠[] := by
      obtain ⟨i,hi⟩ := nonzero
      have inS : i∈S := by by_contra fail; exact (Int.ne_of_gt hi) (ws i fail)
      have h : i ∈ active := List.mem_filter.mpr ⟨inS,by simp [hi]⟩
      intro eq
      simp [eq] at h
    obtain ⟨i,hi,maximal⟩ := select_ratio_max active w (fun j => -x j) positive activeNonempty
    have wi := positive i hi
    let y (j : E) := w i*x j-x i*w j
    have yi : y i=0 := by simp [y,Int.mul_comm]
    have yn (j : E) : 0≤y j := by
      by_cases pj : 0<w j
      · have jS : j∈S := by by_contra no; exact Int.ne_of_gt pj (ws j no)
        have ja : j∈active := List.mem_filter.mpr ⟨jS,by simp [pj]⟩
        have h := maximal j ja
        simp only [Int.mul_neg] at h
        unfold y
        rw [Int.mul_comm (x i) (w j)]
        omega
      · have z : w j=0 := by have h := wn j; omega
        simpa [y,z] using Int.mul_nonneg wi.le (xn j)
    let z (j : E) := y j+delta p (d*x i) j
    have remove : Supported (S.filter fun j => decide (j≠i)) y := by
      intro j hj
      by_cases eq : j=i
      · subst j; exact yi
      · have no : j∉S := fun h => hj (List.mem_filter.mpr ⟨h,by simp [eq]⟩)
        simp [y,xs j no,ws j no]
    have zs : Supported (p::S.filter fun j => decide (j≠i)) z := by
      intro j hj
      have neq : j≠p := fun h => hj (List.mem_cons.mpr (.inl h))
      exact by simp [z,delta,neq,remove j (fun h => hj (List.mem_cons_of_mem _ h))]
    have zn (j : E) : 0≤z j := by
      apply Int.add_nonneg (yn j)
      unfold delta
      split
      · exact Int.mul_nonneg dp.le (xn i)
      · exact le_rfl
    have eq (k : Nat) : evaluation labels C z k=(w i*e)*q k := by
      have f := evaluation_combine labels C y (delta p (d*x i)) 1 (-1) k
      simp only [Int.one_mul,Int.neg_mul,Int.one_mul,Int.sub_neg] at f
      change evaluation labels C z k = _ at f
      rw [f,evaluation_combine,xe,represent,evaluation_single labels nd C p hp]
      rw [← Int.mul_assoc]
      have eq : x i*(d*C p k)=(d*x i)*C p k := by ac_rfl
      rw [eq]
      omega
    exact ⟨i,(List.mem_filter.mp hi).1,wi,w i*e,z,Int.mul_pos wi ep,zs,zn,eq⟩
  · rintro ⟨i,hi,wi,e,x,ep,xs,xn,xe⟩
    let y (j : E) := x j-delta p (x p) j
    have ys : Supported S y := by
      intro j hj
      by_cases eq : j=p
      · subst j
        simp [y,delta]
      · have missing : j∉(p::S.filter fun a => decide (a≠i)) := by
          intro h
          rcases List.mem_cons.mp h with rfl | sub
          · exact eq rfl
          · exact hj (List.mem_filter.mp sub).1
        simp [y,delta,eq,xs j missing]
    have yn (j : E) : 0≤y j := by
      by_cases eq : j=p
      · simp [y,delta,eq]
      · simpa [y,delta,eq] using xn j
    let z (j : E) := d*y j+x p*w j
    have zs : Supported S z := by intro j hj; simp [z,ys j hj,ws j hj]
    have zn (j : E) : 0≤z j :=
      Int.add_nonneg (Int.mul_nonneg dp.le (yn j)) (Int.mul_nonneg (xn p) (wn j))
    have evalY (k : Nat) : evaluation labels C y k=e*q k-x p*C p k := by
      have h := evaluation_combine labels C x (delta p (x p)) 1 1 k
      simpa [y,xe,evaluation_single labels nd C p hp] using h
    have evalZ (k : Nat) : evaluation labels C z k=(d*e)*q k := by
      have f := evaluation_combine labels C y w d (-(x p)) k
      simp only [Int.neg_mul,Int.sub_neg] at f
      change evaluation labels C z k = _ at f
      rw [f,evalY,represent,Int.mul_sub,← Int.mul_assoc]
      have eq : d*(x p*C p k)=x p*(d*C p k) := by ac_rfl
      rw [eq]
      omega
    exact ⟨d*e,z,Int.mul_pos dp ep,zs,zn,evalZ⟩

/-- A face of the old simplex kept away from the inserted point
is unchanged. This is the local compatibility condition for
stellar subdivision on an adjacent simplex. -/
theorem stellar_preserves_face (S F : List E) (w : E → Int)
    (missing : ∃ i∈S, 0<w i ∧ i∉F) (sub : ∀ j∈F, j∈S) (p : E) :
    ∃ i∈S, 0<w i ∧ ∀ j∈F, j∈(p::S.filter fun k => decide (k≠i)) := by
  obtain ⟨i,hi,wi,out⟩ := missing
  refine ⟨i,hi,wi,fun j hj => List.mem_cons_of_mem _ ?_⟩
  have ne : j≠i := fun e => out (e ▸ hj)
  exact List.mem_filter.mpr ⟨sub j hj,by simp [ne]⟩

end Papers.RadonSupport
