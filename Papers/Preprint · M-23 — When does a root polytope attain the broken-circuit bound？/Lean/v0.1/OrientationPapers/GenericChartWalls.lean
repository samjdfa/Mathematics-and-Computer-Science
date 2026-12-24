import OrientationPapers.IntegralFanCircuits

namespace Papers.ConeIndicators

open Papers.RadonSupport

variable {V R : Type} [DecidableEq V]

def bracket (B : List V) (f g : V → Int) : Int := (B.map fun j => f j*g j).sum

theorem bracket_row_combine (B : List V) (f r s : V → Int) (a b : Int) :
    bracket B f (fun i => a*r i-b*s i)=a*bracket B f r-b*bracket B f s := by
  induction B with
  | nil => simp [bracket]
  | cons i B ih =>
    change f i*(a*r i-b*s i)+bracket B f (fun i => a*r i-b*s i) =
      a*(f i*r i+bracket B f r)-b*(f i*s i+bracket B f s)
    rw [ih,Int.mul_sub,Int.mul_add,Int.mul_add]
    have ea : f i*(a*r i)=a*(f i*r i) := by ac_rfl
    have eb : f i*(b*s i)=b*(f i*s i) := by ac_rfl
    omega

private theorem bracket_combine (B : List V) (f g h : V → Int) (a b : Int) :
    bracket B (fun i => a*f i-b*g i) h=a*bracket B f h-b*bracket B g h := by
  induction B with
  | nil => simp [bracket]
  | cons i B ih =>
    change (a*f i-b*g i)*h i+bracket B (fun i => a*f i-b*g i) h =
      a*(f i*h i+bracket B f h)-b*(g i*h i+bracket B g h)
    rw [ih,Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_assoc,Int.mul_assoc]
    omega

theorem bracket_eq_on (B : List V) (f g r : V → Int) (same : ∀ i∈B, f i=g i) :
    bracket B f r=bracket B g r := by
  unfold bracket
  apply congrArg List.sum
  exact List.map_congr_left (fun i hi => by rw [same i hi])

private theorem bracket_row_zero (B : List V) (f r : V → Int) (zero : ∀ i∈B, r i=0) :
    bracket B f r=0 := by
  induction B with
  | nil => rfl
  | cons i B ih => simp [bracket,zero i List.mem_cons_self,ih (fun a ha => zero a (List.mem_cons_of_mem _ ha))]

/-- A homogeneous system with fewer equations than available
coordinates has a nonzero integral kernel vector. The pivot
elimination uses cross multiplication, so no field or ambient
finite-dimensional vector-space package is required. -/
theorem fewer_equations_have_kernel (B : List V) (T : List R) (C : V → R → Int)
    (nd : B.Nodup) (wide : T.length<B.length) :
    ∃ w : V → Int, Supported B w ∧ (∃ i∈B, w i≠0) ∧ ∀ k∈T, bracket B w (fun i => C i k)=0 := by
  classical
  induction T generalizing B C with
  | nil =>
    cases B with
    | nil => simp at wide
    | cons a S =>
      refine ⟨delta a 1,?_ ,⟨a,List.mem_cons_self,by simp [delta]⟩,by simp⟩
      intro i hi
      have ne : i≠a := fun h => hi (List.mem_cons.mpr (.inl h))
      simp [delta,ne]
  | cons p T ih =>
    by_cases zero : ∀ i∈B, C i p=0
    · obtain ⟨w,ws,nz,h⟩ := ih B C nd (by simpa using (Nat.lt_of_succ_lt wide))
      refine ⟨w,ws,nz,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | rest
      · exact bracket_row_zero B w _ zero
      · exact h k rest
    · obtain ⟨a,ha,pa⟩ : ∃ a∈B, C a p≠0 := by
        by_contra! h; exact zero h
      obtain ⟨L,U,form⟩ := member_split B a ha
      let S := L++U
      have parts := Papers.Graph.nodup_parts (form ▸ nd : (L++a::U).Nodup)
      have aOut : a∉S := by
        intro ha
        rcases List.mem_append.mp ha with left|right
        · exact parts.2.2 a left List.mem_cons_self
        · exact (List.nodup_cons.mp parts.2.1).1 right
      have ndS : S.Nodup := Papers.Graph.append_nd L U parts.1 (List.nodup_cons.mp parts.2.1).2
        (fun i hL hU => parts.2.2 i hL (List.mem_cons_of_mem _ hU))
      have width : T.length<S.length := by
        simp [S,form,List.length_append] at wide ⊢
        omega
      let C' (i : V) (k : R) := C a p*C i k-C a k*C i p
      obtain ⟨u,us,⟨i,hi,ui⟩,un⟩ := ih S C' ndS width
      let v (i : V) := if i=a then -bracket S u (fun j => C j p) else C a p*u i
      have inside (i : V) (hi : i∈S) : i∈B := by
        rw [form]
        rcases List.mem_append.mp hi with left | right
        · exact List.mem_append.mpr (.inl left)
        · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ right))
      refine ⟨v,?_ ,⟨i,inside i hi,?_⟩,?_⟩
      · intro j hj
        have ne : j≠a := fun h => hj (h.symm ▸ ha)
        simp [v,ne,us j (fun hs => hj (inside j hs))]
      · have ne : i≠a := fun e => aOut (e ▸ hi)
        simp only [v,if_neg ne]
        exact fun h => (Int.mul_eq_zero.mp h).elim pa ui
      · intro k hk
        have eval : bracket B v (fun j => C j k) =
            C a p*bracket S u (fun j => C j k)-C a k*bracket S u (fun j => C j p) := by
          have same (j : V) (hj : j∈S) : v j=C a p*u j := by
            have ne : j≠a := fun e => aOut (e ▸ hj)
            simp [v,ne]
          have eq := bracket_eq_on S v (fun j => C a p*u j) (fun j => C j k) same
          have mul : bracket S (fun j => C a p*u j) (fun j => C j k)=
              C a p*bracket S u (fun j => C j k) := by
            induction S with
            | nil => simp [bracket]
            | cons j S ih => simp only [bracket,List.map_cons,List.sum_cons] at ih ⊢;
              rw [ih,Int.mul_assoc,Int.mul_add]
          rw [mul] at eq
          have split : bracket B v (fun j => C j k)=v a*C a k+bracket S v (fun j => C j k) := by
            rw [form]
            simp only [bracket,S,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
            omega
          rw [split,eq]
          simp only [v,if_pos rfl,Int.neg_mul]
          rw [Int.mul_comm (bracket S u (fun j => C j p))]
          omega
        rw [eval]
        rcases List.mem_cons.mp hk with rfl | tail
        · exact Int.sub_self _
        · rw [← bracket_row_combine]
          exact un k tail

end Papers.ConeIndicators
