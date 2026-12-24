import OrientationPapers.BarycentricCircuit

namespace Papers.ConeIndicators

open Papers.RadonSupport Papers.BrokenCircuit Papers.FaceQuotientBoundary Papers.OrientedMinors

private theorem sum_nonnegative_of_members (L : List E) (w : E → Int)
    (nonneg : ∀ i∈L, 0≤w i) : 0≤(L.map w).sum := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih => exact Int.add_nonneg (nonneg a List.mem_cons_self)
      (ih (fun i hi => nonneg i (List.mem_cons_of_mem _ hi)))

private theorem sum_zero_members (L : List E) (w : E → Int)
    (nonnegative : ∀ i∈L, 0≤w i) (zero : (L.map w).sum=0) (a : E) (ha : a∈L) : w a=0 := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    have all (i : E) (hi : i∈L) := nonnegative i (List.mem_cons_of_mem _ hi)
    have lo := sum_nonnegative_of_members L w all
    have lb := nonnegative b List.mem_cons_self
    change w b+(L.map w).sum=0 at zero
    rcases List.mem_cons.mp ha with rfl|ht
    · omega
    · exact ih all (by omega) ht

private theorem two_weight_bound {E : Type} [DecidableEq E] (C : E → Nat → Int)
    (B : List E) (nd : B.Nodup) (p : E) (out : p∉B) (distinctColumns : Function.Injective C)
    (section : ∀ i, C i 0=1) (w : E → Int) (d : Int) (d0 : 0<d)
    (nonnegative : ∀ j, 0≤w j) (represented : ∀ k, evaluation B C w k=d*C p k)
    (a : E) (ha : a∈B) : w a<d := by
  have sum : (B.map w).sum=d := by simpa [evaluation,section] using represented 0
  obtain ⟨L,R,form⟩ := member_split B a ha
  have weights : w a+((L++R).map w).sum=d := by
    rw [form] at sum
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at sum ⊢
    omega
  have lower := sum_nonnegative_of_members (L++R) w (fun i _ => nonnegative i)
  by_contra no
  have eq : w a=d := by omega
  have tailZero : ((L++R).map w).sum=0 := by omega
  have matching (j : E) (hj : j∈B) : w j=delta a d j := by
    by_cases ja : j=a
    · simp [ja,eq,delta]
    · have jr : j∈L++R := by
        rw [form] at hj
        simpa [List.mem_append,List.mem_cons,ja] using hj
      simp [delta,ja,sum_zero_members (L++R) w (fun i _ => nonnegative i) tailZero j jr]
  have col (k : Nat) : d*C a k=d*C p k := by
    have e : evaluation B C w k=evaluation B C (delta a d) k := by
      unfold evaluation
      apply congrArg List.sum
      exact List.map_congr_left (fun j hj => by rw [matching j hj])
    rw [evaluation_single B nd C a ha] at e
    exact e.symm.trans (represented k)
  have all : C a=C p := by
    funext k
    have vanish : d*(C a k-C p k)=0 := by rw [Int.mul_sub,col k,Int.sub_self]
    exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp vanish).resolve_left (Int.ne_of_gt d0))
  exact out (distinctColumns all ▸ ha)

theorem deletions_split {E : Type} (k : Int) (B : List E) (t : Int × List E)
    (ht : t∈deleteWord k B) : ∃ L a R, B=L++a::R ∧ t.2=L++R := by
  induction B generalizing k t with
  | nil => simp [deleteWord] at ht
  | cons a B ih =>
    rcases List.mem_cons.mp ht with rfl | tail
    · exact ⟨[],a,B,rfl,rfl⟩
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp tail
      obtain ⟨L,j,R,e,h⟩ := ih (-k) q hq
      exact ⟨a::L,j,R,by simp [e],by simp [h]⟩

theorem nonzero_det_independent {E : Type} [DecidableEq E] (C : E → Nat → Int)
    (rows : List Nat) (U : List E) (nd : U.Nodup)
    (nonzero : determinant (rows.map fun k i => C i k) U≠0) : Papers.RadonSupport.Independent U C U := by
  intro v vs vn i
  by_cases present : i∈U
  · by_contra nz
    apply nonzero
    apply determinant_zero_of_dependence _ U nd v i present nz
    intro r hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    exact vn k
  · exact vs i present

theorem reorder_insertion {E : Type} [DecidableEq E] (L R : List E) (a p : E)
    (nd : (L++a::R).Nodup) : (replacementWord (L++a::R) a p).Perm (p::(L++R)) := by
  have parts := Papers.Graph.nodup_parts nd
  have left : a∉L := fun h => parts.2.2 a h List.mem_cons_self
  have right : a∉R := (List.nodup_cons.mp parts.2.1).1
  have each (S : List E) (outside : a∉S) : (S.map fun i => if i=a then p else i)=S := by
    trans S.map id
    · apply List.map_congr_left
      intro i hi
      have ne : i≠a := fun e => outside (e ▸ hi)
      simp [ne]
    · simp
  unfold replacementWord
  rw [List.map_append,List.map_cons,each L left,each R right,if_pos rfl]
  induction L with
  | nil => exact List.Perm.refl _
  | cons j L ih => exact (.cons j (ih (fun h => left (List.mem_cons_of_mem _ h)))).trans (.swap p j (L++R))

theorem insert_front_distinct {E : Type} (L R : List E) (a p : E)
    (nd : (L++a::R).Nodup) (out : p∉L++a::R) : (p::(L++R)).Nodup := by
  have parts := Papers.Graph.nodup_parts nd
  refine List.nodup_cons.mpr ⟨?_ ,Papers.Graph.append_nd L R parts.1 (List.nodup_cons.mp parts.2.1).2 ?_⟩
  · intro h
    apply out
    rcases List.mem_append.mp h with left | right
    · exact List.mem_append.mpr (.inl left)
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ right))
  · exact fun j hj hR => parts.2.2 j hj (List.mem_cons_of_mem _ hR)

/-- A nonempty normalized basis simplex expands, in the actual
circuit quotient, into smaller nonzero-determinant words. The zero
barycentric weights have no surviving contribution. -/
theorem lower_volume_expansion (C : Fin n → Nat → Int) (rows : List Nat)
    (B : List (Fin n)) (nd : B.Nodup) (nonzero : determinant (rows.map fun k i => C i k) B≠0)
    (section : ∀ i, C i 0=1) (distinctColumns : Function.Injective C)
    (notEmpty : ¬ EmptySimplex (List.finRange n) C B) :
    ∃ V : WordSum (Fin n),
      SameClass (circuitWord (integralSpanRules C)) [(1,B)] V ∧
      ∀ t∈V, t.2.length=B.length ∧ t.2.Nodup ∧ determinant (rows.map fun k i => C i k) t.2≠0 ∧
        (determinant (rows.map fun k i => C i k) t.2).natAbs <
          (determinant (rows.map fun k i => C i k) B).natAbs := by
  classical
  have fail : ∃ p (w : Fin n → Int) d, p∉B ∧ Supported B w ∧
      (∀ i, 0≤w i) ∧ 0<d ∧ ∀ k, evaluation (List.finRange n) C w k=d*C p k := by
    by_contra! none
    apply notEmpty
    intro p _ w ws wn d dp represented
    by_contra absent
    exact none p w d absent ws wn dp represented
  obtain ⟨p,w,d,out,supported,nonnegative,d0,global⟩ := fail
  have represented (k : Nat) : evaluation B C w k=d*C p k :=
    (evaluation_extend_supported B (List.finRange n) C w nd (Papers.Graph.fin_nd n) supported
      (fun j _ => Papers.Graph.fin_mem n j) k).trans (global k)
  have ind := nonzero_det_independent C rows B nd nonzero
  let A := (deleteWord 1 B).map fun t => (t.1,p::t.2)
  let keep (t : Int × List (Fin n)) := decide (determinant (rows.map fun k i => C i k) t.2≠0)
  let V := A.filter keep
  have expand : SameClass (circuitWord (integralSpanRules C)) [(1,B)] A := by
    intro f desc
    have e := barycentric_replace_class C B p nd out ind w d d0 supported nonnegative represented f desc
    have s := evaluate_deleteWord (1 : Int) B (fun J => f (p::J))
    simpa [A,evaluate,List.map_map,Function.comp_def,Int.one_mul] using e.trans s.symm
  have term (t : Int × List (Fin n)) (ht : t∈A) :
      (t.2.Nodup ∧ determinant (rows.map fun k i => C i k) t.2≠0 ∧
        (determinant (rows.map fun k i => C i k) t.2).natAbs <
          (determinant (rows.map fun k i => C i k) B).natAbs) ∨
        ∀ f, Descends (circuitWord (integralSpanRules C)) f → f t.2=0 := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    obtain ⟨L,a,R,split,e⟩ := deletions_split 1 B z hz
    have aB : a∈B := by simp [split]
    by_cases z0 : w a=0
    · right
      intro f df
      rw [e]
      exact inactive_replacement_zero C L R a p (split ▸ nd) (split ▸ out) (split ▸ ind) w d d0
        (split ▸ supported) nonnegative (split ▸ represented) z0 f df
    · left
      have proper := two_weight_bound C B nd p out distinctColumns section w d d0 nonnegative represented a aB
      have positive : 0<w a := lt_of_le_of_ne (nonnegative a) (Ne.symm z0)
      obtain ⟨detNe,less⟩ := replacementWord_smaller C rows B nd a p aB w d represented positive proper nonzero
      rw [e]
      have eq := determinant_perm_abs (rows.map fun k i => C i k) (replacementWord B a p) (p::(L++R))
        (by rw [split]; exact reorder_insertion L R a p (split ▸ nd))
      have nd' := insert_front_distinct L R a p (split ▸ nd) (split ▸ out)
      exact ⟨nd',fun h => (Int.natAbs_pos.mpr detNe).ne' (eq.trans (by simp [h])),eq.symm ▸ less⟩
  have termDetZero (t : Int × List (Fin n)) (ht : t∈A) (absent : keep t=false)
      (f : List (Fin n) → Int) (df : Descends (circuitWord (integralSpanRules C)) f) : f t.2=0 := by
    rcases term t ht with ⟨_,nonzero,_⟩ | van
    · simp [keep,nonzero] at absent
    · exact van f df
  have keptNonzero (t : Int × List (Fin n)) (ht : t∈V) :
      t.2.length=B.length ∧ t.2.Nodup ∧ determinant (rows.map fun k i => C i k) t.2≠0 ∧
        (determinant (rows.map fun k i => C i k) t.2).natAbs <
          (determinant (rows.map fun k i => C i k) B).natAbs := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    obtain ⟨L,a,R,split,e⟩ := deletions_split 1 B z hz
    have az : w a≠0 := by
      intro z0
      have rep := replacementWord_det C rows B nd a p (by simp [split]) w d represented
      rw [z0,Int.zero_mul] at rep
      have vanish := (Int.mul_eq_zero.mp rep).resolve_left (Int.ne_of_gt d0)
      have eq := determinant_perm_abs (rows.map fun k i => C i k) (replacementWord B a p) (p::(L++R))
        (by rw [split]; exact reorder_insertion L R a p (split ▸ nd))
      rw [vanish] at eq
      have nz : determinant (rows.map fun k i => C i k) (p::z.2)≠0 := by
        simpa [keep] using (List.mem_filter.mp ht).2
      rw [e] at nz
      exact (Int.natAbs_pos.mpr nz).ne' eq.symm
    have pos := lt_of_le_of_ne (nonnegative a) (Ne.symm az)
    have proper := two_weight_bound C B nd p out distinctColumns section w d d0 nonnegative represented a (by simp [split])
    obtain ⟨nz,less⟩ := replacementWord_smaller C rows B nd a p (by simp [split]) w d represented pos proper nonzero
    have eq := determinant_perm_abs (rows.map fun k i => C i k) (replacementWord B a p) (p::(L++R))
      (by rw [split]; exact reorder_insertion L R a p (split ▸ nd))
    rw [e]
    have equalLength : (p::(L++R)).length=B.length := by
      simp [split,List.length_append]; omega
    exact ⟨equalLength,insert_front_distinct L R a p (split ▸ nd) (split ▸ out),
      fun h => (Int.natAbs_pos.mpr nz).ne' (eq.trans (by simp [h])),eq.symm ▸ less⟩
  refine ⟨V,?_ ,keptNonzero⟩
  intro f df
  rw [expand f df]
  have remove (X : WordSum (Fin n)) (inc : ∀ t∈X, t∈A) : evaluate X f=evaluate (X.filter keep) f := by
    induction X with
    | nil => rfl
    | cons t X ih =>
      have rest := ih (fun j hj => inc j (List.mem_cons_of_mem _ hj))
      cases dec : keep t
      · have g := termDetZero t (inc t List.mem_cons_self) dec f df
        simp [evaluate,List.filter_cons,dec,g,show evaluate X f=evaluate (X.filter keep) f from rest]
      · simp [evaluate,List.filter_cons,dec,show evaluate X f=evaluate (X.filter keep) f from rest]
  exact remove A (fun _ h => h)

end Papers.ConeIndicators
