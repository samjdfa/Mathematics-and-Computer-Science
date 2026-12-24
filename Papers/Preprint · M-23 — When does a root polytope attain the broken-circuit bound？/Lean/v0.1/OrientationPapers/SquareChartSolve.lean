import OrientationPapers.RadonSpanning

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.FaceQuotientBoundary

variable {A B : Type} [DecidableEq A] [DecidableEq B]

private theorem bracket_scale (L : List A) (f r : A → Int) (a : Int) :
    bracket L (fun i => a*f i) r=a*bracket L f r := by
  induction L with
  | nil => simp [bracket]
  | cons i L ih =>
    simp only [bracket,List.map_cons,List.sum_cons] at ih ⊢
    rw [Int.mul_assoc,ih,Int.mul_add]

private theorem bracket_delta (L : List A) (nd : L.Nodup) (a : A) (ha : a∈L)
    (d : Int) (r : A → Int) : bracket L (delta a d) r=d*r a :=
  evaluation_single L nd (fun j (_ : Nat) => r j) a ha d 0

/-- A square integral chart with zero kernel solves every right
hand side after clearing a nonzero denominator. The pivot is
eliminated in both the matrix and the right hand side. -/
theorem square_chart_solve (cols : List A) (rows : List B) (M : A → B → Int)
    (cn : cols.Nodup) (rn : rows.Nodup) (square : cols.length=rows.length)
    (inject : ∀ v, Supported cols v → (∀ k∈rows, bracket cols v (fun i => M i k)=0) → ∀ i, v i=0)
    (q : B → Int) : ∃ d≠0, ∃ v, Supported cols v ∧ ∀ k∈rows, bracket cols v (fun i => M i k)=d*q k := by
  classical
  induction cols generalizing rows M q with
  | nil =>
    cases rows with
    | nil => exact ⟨1,by simp,fun _ => 0,fun _ _ => rfl,by simp⟩
    | cons r rs => simp at square
  | cons a cols ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp cn
    have existsPivot : ∃ p∈rows, M a p≠0 := by
      by_contra! zero
      have ds : Supported (a::cols) (delta a 1) := by
        intro j hj
        have ne : j≠a := fun h => hj (List.mem_cons.mpr (.inl h))
        simp [delta,ne]
      have z (k : B) (hk : k∈rows) : bracket (a::cols) (delta a 1) (fun i => M i k)=0 := by
        rw [bracket_delta _ cn a List.mem_cons_self,zero k hk,Int.mul_zero]
      have h := inject (delta a 1) ds z a
      simp [delta] at h
    obtain ⟨p,hp,mp⟩ := existsPivot
    obtain ⟨L,R,form⟩ := member_split rows p hp
    let rr := L++R
    have parts := Papers.Graph.nodup_parts (form ▸ rn : (L++p::R).Nodup)
    have rd : rr.Nodup := Papers.Graph.append_nd L R parts.1 (List.nodup_cons.mp parts.2.1).2
      (fun i hi hr => parts.2.2 i hi (List.mem_cons_of_mem _ hr))
    have size : cols.length=rr.length := by
      simp [rr,form,List.length_append] at square ⊢
      omega
    have rowSub (k : B) (hk : k∈rr) : k∈rows := by
      rw [form]
      rcases List.mem_append.mp hk with h | h
      · exact List.mem_append.mpr (.inl h)
      · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))
    let μ := M a p
    let C (i : A) (k : B) := μ*M i k-M a k*M i p
    let rhs (k : B) := μ*q k-M a k*q p
    have lift (w : A → Int) (ws : Supported cols w) (h : Int) : ∃ v,
        Supported (a::cols) v ∧ v a=h-bracket cols w (fun i => M i p) ∧
        (∀ i, i≠a → v i=μ*w i) ∧
        ∀ k, bracket (a::cols) v (fun i => M i k)=h*M a k+bracket cols w (fun i => C i k) := by
      let v (i : A) := if i=a then h-bracket cols w (fun i => M i p) else μ*w i
      have val : v a=h-bracket cols w (fun i => M i p) := by simp [v]
      have other (i : A) (hi : i≠a) : v i=μ*w i := by simp [v,hi]
      refine ⟨v,?_ ,val,other,?_⟩
      · intro i hi
        have ne : i≠a := fun e => hi (List.mem_cons.mpr (.inl e))
        have nocol : i∉cols := fun h => hi (List.mem_cons_of_mem _ h)
        simp [v,ne,ws i nocol]
      · intro k
        have tailEq : bracket cols v (fun i => M i k)=μ*bracket cols w (fun i => M i k) := by
          rw [← bracket_scale]
          exact bracket_eq_on cols _ _ _ (fun i hi => other i (fun e => out (e ▸ hi)))
        change v a*M a k+bracket cols v (fun i => M i k)=_
        rw [val,tailEq,bracket_row_combine cols w (fun i => M i k) (fun i => M i p) μ (M a k),Int.sub_mul,
          Int.mul_comm (bracket cols w (fun i => M i p)) (M a k)]
        omega
    have C_injective (w : A → Int) (ws : Supported cols w)
        (null : ∀ k∈rr, bracket cols w (fun i => C i k)=0) : ∀ i, w i=0 := by
      obtain ⟨v,vs,_,away,eval⟩ := lift w ws 0
      have all (k : B) (hk : k∈rows) : bracket (a::cols) v (fun i => M i k)=0 := by
        rw [eval,Int.zero_mul,Int.zero_add,form,List.mem_append,List.mem_cons] at hk ⊢
        rcases hk with l | rfl | r
        · exact null k (List.mem_append.mpr (.inl l))
        · have z (j : A) : C j p=0 := by simp [C,μ]
          simp [bracket,z]
        · exact null k (List.mem_append.mpr (.inr r))
      have gone := inject v vs all
      intro i
      by_cases eq : i=a
      · subst i; exact ws a out
      · exact (Int.mul_eq_zero.mp ((away i eq).symm.trans (gone i))).resolve_left mp
    obtain ⟨d,d0,w,ws,eq⟩ := ih rr C nd rd size C_injective rhs
    obtain ⟨v,vs,_,_,eval⟩ := lift w ws (d*q p)
    refine ⟨μ*d,Int.mul_ne_zero mp d0,v,vs,?_⟩
    intro k hk
    have solveRow (k : B) (hk : k∈rr) : bracket (a::cols) v (fun i => M i k)=μ*d*q k := by
      rw [eval,eq k hk]
      unfold rhs
      rw [Int.mul_sub]
      have cancel : d*(M a k*q p)=d*q p*M a k := by ac_rfl
      have agree : d*(μ*q k)=μ*d*q k := by ac_rfl
      omega
    rw [form,List.mem_append,List.mem_cons] at hk
    rcases hk with inside | rfl | inside
    · exact solveRow k (List.mem_append.mpr (.inl inside))
    · have z (j : A) : C j p=0 := by simp [C,μ]
      rw [eval,show bracket cols w (fun j => C j p)=0 by simp [bracket,z],Int.add_zero]
      ac_rfl
    · exact solveRow k (List.mem_append.mpr (.inr inside))

/-- Equal top counts give a cleared spanning relation over the
actual fan for every word already expanded in NBC coordinates. -/
theorem equal_count_spans (C : Fin n → Nat → Int)
    (T : SectionTriangulation (List.finRange n) C) (positive : ∃ k, ∀ i, 0<C i k)
    (fan nbc : List (List (Fin n))) (fnd : fan.Nodup) (nnd : nbc.Nodup)
    (size : fan.length=nbc.length) (faces : ∀ U∈fan, T.face U ∧ U.Pairwise (·<·))
    (expansion : List (Fin n) → WordSum (Fin n))
    (valid : ∀ U∈fan, SameClass (circuitWord (integralSpanRules C)) [(1,U)] (expansion U))
    (covers : ∀ U∈fan, ∀ t∈expansion U, t.2∈nbc)
    (U : List (Fin n)) (W : WordSum (Fin n))
    (expanded : SameClass (circuitWord (integralSpanRules C)) [(1,U)] W)
    (coverage : ∀ t∈W, t.2∈nbc) :
    ∃ d≠0, ∃ c : List (Fin n) → Int,
      SameClass (circuitWord (integralSpanRules C)) [(d,U)] (fan.map fun V => (c V,V)) := by
  let M (V J : List (Fin n)) := expansionMatrix expansion J V
  have inject (x : List (Fin n) → Int) (xs : Supported fan x)
      (zero : ∀ J∈nbc, bracket fan x (fun V => M V J)=0) : ∀ V, x V=0 := by
    have gone := actual_fan_expansion_injective C T positive fan nbc fnd nnd faces expansion valid covers x
      (fun J hJ => by simpa [bracket,M,Int.mul_comm] using zero J hJ)
    intro V
    by_cases hv : V∈fan
    · exact gone V hv
    · exact xs V hv
  obtain ⟨d,d0,c,cs,eq⟩ := square_chart_solve fan nbc M fnd nnd size inject (coefficient W)
  refine ⟨d,d0,c,?_⟩
  intro g dg
  have h := expansionMatrix_evaluates _ fan nbc nnd expansion valid covers c g dg
  have hW := evaluate_coordinates W nbc nnd coverage g
  have e := expanded g dg
  have factor (J : List (Fin n)) (hJ : J∈nbc) :
      (fan.map fun V => expansionMatrix expansion J V*c V).sum*g J=d*(coefficient W J*g J) := by
    have q := eq J hJ
    simp only [bracket,M,Int.mul_comm (c _)] at q
    rw [q,Int.mul_assoc]
  rw [List.map_congr_left factor] at h
  have pull (L : List (List (Fin n))) :
      (L.map fun J => d*(coefficient W J*g J)).sum=d*(L.map fun J => coefficient W J*g J).sum := by
    induction L with
    | nil => simp
    | cons t L ih => simp [ih,Int.mul_add]
  rw [pull,← hW,← e] at h
  simpa [evaluate,List.map_map,Function.comp_def,Int.mul_assoc] using h.symm

end Papers.ConeIndicators
