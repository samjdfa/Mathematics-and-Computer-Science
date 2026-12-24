import OrientationPapers.NBCTransversal

namespace Papers.FaceQuotientBoundary

variable {E : Type} [DecidableEq E]

def coefficient (T : WordSum E) (w : List E) : Int :=
  (T.map (fun t => if t.2=w then t.1 else 0)).sum

/-- Regroup a word sum along a list of its distinct words. -/
theorem evaluate_coordinates (T : WordSum E) (W : List (List E)) (nd : W.Nodup)
    (cover : ∀ t∈T, t.2∈W) (f : List E → Int) :
    evaluate T f=(W.map fun w => coefficient T w*f w).sum := by
  induction T with
  | nil =>
    have z (l : List (List E)) : (l.map (fun _ => (0 : Int))).sum=0 := by
      induction l <;> simp_all
    simpa [evaluate,coefficient] using (z W).symm
  | cons a T ih =>
    have mem := cover a List.mem_cons_self
    have tail := ih (fun x hx => cover x (List.mem_cons_of_mem _ hx))
    have eq : (W.map fun w => coefficient (a::T) w*f w) =
        W.map (fun w => (if w=a.2 then a.1*f w else 0)+coefficient T w*f w) := by
      apply List.map_congr_left
      intro w _
      by_cases h : w=a.2
      · subst w; simp [coefficient,Int.add_mul]
      · simp [coefficient,h,Ne.symm h]
    have add (L : List (List E)) (g h : List E → Int) :
        (L.map (fun i => g i+h i)).sum=(L.map g).sum+(L.map h).sum := by
      induction L with
      | nil => rfl
      | cons b bs ih => simp only [List.map_cons,List.sum_cons,ih]; omega
    rw [eq,add]
    have v :
        (W.map fun w => (if w=a.2 then a.1*f w else 0)) =
        W.map (fun w => RadonSupport.delta a.2 a.1 w*f w) := by
      apply List.map_congr_left
      intro w _
      by_cases e : w=a.2 <;> simp [RadonSupport.delta,e]
    rw [v]
    change a.1*f a.2+evaluate T f=
      RadonSupport.evaluation W (fun w (_ : Nat) => f w) (RadonSupport.delta a.2 a.1) 0+
        (W.map fun w => coefficient T w*f w).sum
    rw [RadonSupport.evaluation_single W nd _ a.2 mem a.1 0,tail]

end Papers.FaceQuotientBoundary

namespace Papers.BrokenCircuit

open FaceQuotientBoundary

variable {n : ℕ} (cl : SpanRules n)

def orderedInsert (a : Fin n) : List (Fin n) → List (Fin n)
  | [] => [a]
  | b::bs => if a<b then a::b::bs else b::orderedInsert a bs

def orderWord : List (Fin n) → List (Fin n)
  | [] => []
  | a::as => orderedInsert a (orderWord as)

theorem orderedInsert_perm (a : Fin n) (as : List (Fin n)) :
    (a::as).Perm (orderedInsert a as) := by
  induction as with
  | nil => rfl
  | cons b bs ih =>
    rw [orderedInsert]
    split
    · rfl
    · exact (List.Perm.swap b a bs).trans (List.Perm.cons b ih)

theorem orderWord_perm (as : List (Fin n)) : as.Perm (orderWord as) := by
  induction as with
  | nil => rfl
  | cons a as ih => exact (.cons a ih).trans (orderedInsert_perm a (orderWord as))

theorem orderedInsert_sorted (a : Fin n) (as : List (Fin n))
    (sorted : as.Pairwise (·<·)) (fresh : a∉as) :
    (orderedInsert a as).Pairwise (·<·) := by
  induction as with
  | nil => simp [orderedInsert]
  | cons b bs ih =>
    have h := List.pairwise_cons.mp sorted
    by_cases lt : a<b
    · rw [orderedInsert,if_pos lt]
      exact List.pairwise_cons.mpr ⟨fun k hk => (List.mem_cons.mp hk).elim
        (fun e => e.symm ▸ lt) (fun m => lt.trans (h.1 k m)),sorted⟩
    · rw [orderedInsert,if_neg lt]
      have ne : a≠b := fun e => fresh (List.mem_cons.mpr (Or.inl e))
      have ba : b<a := by omega
      refine List.pairwise_cons.mpr ⟨?_ , ih h.2 (fun yes => fresh (List.mem_cons_of_mem _ yes))⟩
      intro k hk
      rcases List.mem_cons.mp ((orderedInsert_perm a bs).mem_iff.mpr hk) with rfl | m
      · exact ba
      · exact h.1 k m

theorem orderWord_sorted (as : List (Fin n)) (nd : as.Nodup) :
    (orderWord as).Pairwise (·<·) := by
  induction as with
  | nil => simp [orderWord]
  | cons a as ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    exact orderedInsert_sorted a _ (ih nd) (fun h => fresh ((orderWord_perm as).mem_iff.mpr h))

theorem support_perm {a b : List (Fin n)} (h : a.Perm b) : supportOf a=supportOf b := by
  funext i
  simp [supportOf,h.mem_iff]

/-- Every independent face has an integral expansion in increasing
NBC words, supported in exactly the same span as the face. -/
theorem sorted_nbc_expansion (w : List (Fin n)) (nd : w.Nodup)
    (ind : Independent cl (supportOf w)) :
    ∃ U : WordSum (Fin n), SameClass (circuitWord cl) [(1,w)] U ∧
      ∀ c v, (c,v)∈U → v.Nodup ∧ v.Pairwise (·<·) ∧ nbcWord cl v ∧
        SameSpan cl (supportOf w) (supportOf v) := by
  classical
  obtain ⟨T,hT,expansion⟩ := nbc_expansion cl w nd ind
  have order (t : Int × List (Fin n)) :
      ∃ σ : Int, σ*σ=1 ∧ ∀ f, Descends (circuitWord cl) f →
        f t.2=σ*f (orderWord t.2) := by
    obtain ⟨σ,sq,h⟩ := permutations_oriented (circuit := circuitWord cl) (orderWord_perm t.2)
    exact ⟨σ,sq,fun f hf => by simpa using h f hf [] []⟩
  let normal (t : Int × List (Fin n)) := (t.1*(order t).choose,orderWord t.2)
  refine ⟨T.map normal,?_ ,?_⟩
  · intro f hf
    rw [hT f hf]
    unfold evaluate
    simp only [List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    rw [(order t).choose_spec.2 f hf]
    simp [normal,Int.mul_assoc]
  · intro c v hv
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp hv
    have vEq := congrArg Prod.snd eq
    have ⟨uND,uNb,uSpan⟩ := expansion t.1 t.2 (by cases t; exact ht)
    change orderWord t.2=v at vEq
    subst v
    refine ⟨(orderWord_perm _).nodup_iff.mp uND,orderWord_sorted _ uND,?_ ,?_⟩
    · rwa [← support_perm (orderWord_perm t.2)]
    · rwa [← support_perm (orderWord_perm t.2)]

theorem same_span_coordinates_unique
    (self : ∀ s i, Selected s i → cl.spans s i)
    (empty : ∀ i, ¬cl.spans (supportOf []) i)
    (W : List (List (Fin n))) (nd : W.Nodup)
    (span : ∀ u∈W, ∀ v∈W, SameSpan cl (supportOf u) (supportOf v))
    (basis : ∀ w∈W, w.Nodup ∧ w.Pairwise (·<·) ∧ nbcWord cl w)
    (U V : WordSum (Fin n)) (coversU : ∀ x∈U, x.2∈W)
    (coversV : ∀ x∈V, x.2∈W) (equal : SameClass (circuitWord cl) U V) :
    ∀ w∈W, coefficient U w=coefficient V w := by
  let c (w : List (Fin n)) := coefficient U w-coefficient V w
  have rel : SameClass (circuitWord cl) (W.map fun w => (c w,w)) [] := by
    intro f hf
    have hx := equal f hf
    rw [evaluate_coordinates U W nd coversU f,evaluate_coordinates V W nd coversV f] at hx
    have sub (L : List (List (Fin n))) (g h : List (Fin n) → Int) :
        (L.map (fun a => g a-h a)).sum=(L.map g).sum-(L.map h).sum := by
      induction L with
      | nil => rfl
      | cons a as ih => simp only [List.map_cons,List.sum_cons,ih]; omega
    simp only [evaluate,List.map_map,Function.comp_def,List.map_nil,List.sum_nil,c,Int.sub_mul,sub]
    omega
  intro w hw
  have z := nbc_span_independence cl self empty W nd span basis c rel w hw
  exact Int.sub_eq_zero.mp z

end Papers.BrokenCircuit
