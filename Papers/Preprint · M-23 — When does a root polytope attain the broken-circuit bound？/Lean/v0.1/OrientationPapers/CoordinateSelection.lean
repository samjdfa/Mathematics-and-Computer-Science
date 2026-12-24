import OrientationPapers.DeterminantPivot

namespace Papers.RadonSupport

variable {E : Type} [DecidableEq E]

private theorem evaluation_uses_support {S : List E} {C : E → Nat → Int}
    {w : E → Int} {a : E} (outside : a∉S) (tail : Supported S w) (k : Nat) :
    evaluation (a::S) C w k=evaluation S C w k := by
  simp [evaluation,tail a outside]

private theorem eliminated_evaluation (S : List E) (C : E → Nat → Int)
    (a : E) (p : Nat) (w : E → Int) (k : Nat) :
    evaluation S (fun j l => C a p*C j l-C j p*C a l) w k =
      C a p*evaluation S C w k-evaluation S C w p*C a k := by
  induction S with
  | nil => simp [evaluation]
  | cons e S ih =>
    change w e*(C a p*C e k-C e p*C a k)+
        evaluation S (fun j l => C a p*C j l-C j p*C a l) w k =
      C a p*(w e*C e k+evaluation S C w k)-
        (w e*C e p+evaluation S C w p)*C a k
    rw [ih]
    simp only [Int.mul_sub,Int.mul_add,Int.add_mul]
    have a₁ : w e*(C a p*C e k)=C a p*(w e*C e k) := by ac_rfl
    have a₂ : w e*(C e p*C a k)=(w e*C e p)*C a k := by ac_rfl
    rw [a₁,a₂]
    omega

private theorem eliminate_columns_independent (S : List E) (C : E → Nat → Int)
    (a : E) (outside : a∉S) (p : Nat) (nz : C a p≠0)
    (ind : Independent (a::S) C (a::S)) :
    Independent S (fun j k => C a p*C j k-C j p*C a k) S := by
  intro w ws null i
  let v (j : E) : Int := if j=a then -evaluation S C w p else C a p*w j
  have vs : Supported (a::S) v := by
    intro j hj
    have ne : j≠a := fun h => hj (List.mem_cons.mpr (.inl h))
    have missing : j∉S := fun h => hj (List.mem_cons_of_mem _ h)
    simp [v,ne,ws j missing]
  have agreement (k : Nat) : evaluation S C v k=C a p*evaluation S C w k := by
    rw [← scale_evaluation]
    unfold evaluation
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have ne : j≠a := fun h => outside (h ▸ hj)
    simp [v,ne]
  have vanishes (k : Nat) : evaluation (a::S) C v k=0 := by
    change v a*C a k+evaluation S C v k=0
    simp only [v,if_pos rfl,agreement,Int.neg_mul]
    have eq := null k
    rw [eliminated_evaluation] at eq
    omega
  by_cases absent : i∈S
  · have ne : i≠a := fun h => outside (h ▸ absent)
    have h := ind v vs vanishes i
    rw [show v i=C a p*w i by simp [v,ne]] at h
    exact (Int.mul_eq_zero.mp h).resolve_left nz
  · exact ws i absent

/-- Independent integer columns admit exactly as many distinct
coordinate rows on which the column restriction is still
independent. The proof uses a denominator-free pivot. -/
theorem independent_coordinate_minor (S : List E) (C : E → Nat → Int)
    (distinct : S.Nodup) (ind : Independent S C S) :
    ∃ rows : List Nat, rows.Nodup ∧ rows.length=S.length ∧
      (∀ k∈rows, ∃ i∈S, C i k≠0) ∧
      OrientedMinors.determinant (rows.map fun k i => C i k) S≠0 ∧
      ∀ w, Supported S w → (∀ k∈rows, evaluation S C w k=0) → ∀ i, w i=0 := by
  induction S generalizing C with
  | nil => exact ⟨[],by simp,rfl,by simp,by simp [OrientedMinors.determinant],fun w hs _ i => hs i (by simp)⟩
  | cons a S ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp distinct
    have pivot : ∃ p, C a p≠0 := by
      by_contra! no
      have support : Supported (a::S) (delta a 1) := by
        intro i hi
        have eq : i≠a := fun e => hi (List.mem_cons.mpr (.inl e))
        simp [delta,eq]
      have zero (k : Nat) : evaluation (a::S) C (delta a 1) k=0 := by
        rw [evaluation_single (a::S) distinct C a List.mem_cons_self,no,Int.mul_zero]
      have h := ind (delta a 1) support zero a
      simp [delta] at h
    obtain ⟨p,hp⟩ := pivot
    let C' (j : E) (k : Nat) := C a p*C j k-C j p*C a k
    obtain ⟨rows,rowND,size,active,minor,inject⟩ := ih C' nd
      (eliminate_columns_independent S C a out p hp ind)
    have no : p∉rows := by
      intro mem
      obtain ⟨i,hi,nonzero⟩ := active p mem
      exact nonzero (by simp [C',Int.mul_comm])
    refine ⟨p::rows,List.nodup_cons.mpr ⟨no,rowND⟩,by simp [size],?_ ,?_ ,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | tail
      · exact ⟨a,List.mem_cons_self,hp⟩
      · obtain ⟨i,hi,nonzero⟩ := active k tail
        by_cases eq : C a k=0
        · exact ⟨i,List.mem_cons_of_mem _ hi,fun he => nonzero (by simp [C',eq,he])⟩
        · exact ⟨a,List.mem_cons_self,eq⟩
    · intro zero
      have reduced := Papers.OrientedMinors.determinant_pivot_reduction C a p rows S
      rw [zero,Int.mul_zero] at reduced
      exact (Int.mul_eq_zero.mp reduced.symm).elim hp minor
    · intro w ws z i
      let tail (j : E) := if j=a then 0 else w j
      have ts : Supported S tail := by
        intro j hj
        by_cases eq : j=a
        · simp [tail,eq]
        · simp [tail,eq,ws j (fun h => (List.mem_cons.mp h).elim eq hj)]
      have rest (k : Nat) : evaluation S C tail k=evaluation S C w k := by
        unfold evaluation
        apply congrArg List.sum
        apply List.map_congr_left
        intro j hj
        have ne : j≠a := fun e => out (e ▸ hj)
        simp [tail,ne]
      have e (k : Nat) (hk : k∈p::rows) : evaluation S C w k=-(w a*C a k) := by
        have q := z k hk
        change w a*C a k+evaluation S C w k=0 at q
        omega
      have tzero (k : Nat) (hk : k∈rows) : evaluation S C' tail k=0 := by
        rw [eliminated_evaluation,rest,rest,e k (List.mem_cons_of_mem _ hk),e p List.mem_cons_self]
        simp only [Int.mul_neg,Int.neg_mul]
        have eq : C a p*(w a*C a k)=w a*C a p*C a k := by ac_rfl
        rw [eq,Int.sub_self]
      have tailZero := inject tail ts tzero
      have wAway (j : E) (ne : j≠a) : w j=0 := by simpa [tail,ne] using tailZero j
      by_cases eq : i=a
      · subst i
        have tailGone : evaluation S C w p=0 := by
          have sub (w' : List E) (included : ∀ j∈w', j∈S) : evaluation w' C w p=0 := by
            induction w' with
            | nil => rfl
            | cons j w' ih =>
              have je : j≠a := fun eq => out (eq ▸ included j List.mem_cons_self)
              simp [evaluation,wAway j je,ih (fun k hk => included k (List.mem_cons_of_mem _ hk))]
          exact sub S (fun _ h => h)
        have h := e p List.mem_cons_self
        rw [tailGone] at h
        have prod : w a*C a p=0 := by omega
        exact (Int.mul_eq_zero.mp prod).resolve_right hp
      · exact wAway i eq

theorem independent_coordinate_rows (S : List E) (C : E → Nat → Int)
    (distinct : S.Nodup) (ind : Independent S C S) :
    ∃ rows : List Nat, rows.Nodup ∧ rows.length=S.length ∧
      (∀ k∈rows, ∃ i∈S, C i k≠0) ∧
      ∀ w, Supported S w → (∀ k∈rows, evaluation S C w k=0) → ∀ i, w i=0 := by
  obtain ⟨rows,nd,size,active,_,detect⟩ := independent_coordinate_minor S C distinct ind
  exact ⟨rows,nd,size,active,detect⟩

end Papers.RadonSupport
