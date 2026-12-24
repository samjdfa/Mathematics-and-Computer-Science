import OrientationPapers.NBCStraighten

namespace Papers.BrokenCircuit

variable {n : ℕ} (cl : SpanRules n)

theorem circuit_exchange_independent {S C : Mask n} {a b : Fin n}
    (Snd : Independent cl S) (circ : Circuit cl C)
    (ca : Selected C a) (cb : Selected C b) (ab : a≠b)
    (sub : Included («omit» C a) S) (absent : ¬Selected S a) :
    Independent cl (adjoin («omit» S b) a) := by
  let T := adjoin («omit» S b) a
  let D := «omit» S b
  have bs : Selected S b := sub b (selected_omit.mpr ⟨cb,Ne.symm ab⟩)
  have bspan : cl.spans T b := cl.mono (by
    intro i hi
    obtain ⟨ci,ne⟩ := selected_omit.mp hi
    by_cases eq : i=a
    · exact selected_adjoin.mpr (Or.inr eq)
    · exact selected_adjoin.mpr (Or.inl (selected_omit.mpr ⟨sub i (selected_omit.mpr ⟨ci,eq⟩),ne⟩)))
    (circuit_spans_omitted cl circ cb)
  intro j hj bad
  by_cases ja : j=a
  · subst j
    have out : ¬ Selected D a := fun h => absent (selected_omit.mp h).1
    have aspan : cl.spans D a := by simpa only [T,omit_adjoin D a out] using bad
    exact Snd b bs (cl.cut aspan bspan)
  · have jd := (selected_adjoin.mp hj).resolve_right ja
    have js := (selected_omit.mp jd).1
    have jb := (selected_omit.mp jd).2
    let base := «omit» D j
    have notj : ¬ cl.spans base j := by
      intro h
      exact Snd j js (cl.mono (fun i hi => selected_omit.mpr
        ⟨(selected_omit.mp (selected_omit.mp hi).1).1,(selected_omit.mp hi).2⟩) h)
    have sub₁ : Included («omit» T j) (adjoin base a) := by
      intro i hi
      obtain ⟨inT,ij⟩ := selected_omit.mp hi
      rcases selected_adjoin.mp inT with h | h
      · exact selected_adjoin.mpr (Or.inl (selected_omit.mpr ⟨h,ij⟩))
      · exact selected_adjoin.mpr (Or.inr h)
    have spanA := cl.exchange notj (cl.mono sub₁ bad)
    rw [show adjoin base j=D from adjoin_omit D j jd] at spanA
    exact Snd b bs (cl.cut spanA bspan)

def supportOf (w : List (Fin n)) : Mask n := fun i => decide (i∈w)

@[simp] theorem supportOf_selected (w : List (Fin n)) (i : Fin n) :
    Selected (supportOf w) i ↔ i∈w := by simp [supportOf,Selected]

def nbcWord (cl : SpanRules n) (w : List (Fin n)) : Prop :=
  Independent cl (supportOf w) ∧ ¬ ContainsBrokenCircuit cl (supportOf w)

def circuitWord (cl : SpanRules n) (w : List (Fin n)) : Prop := Circuit cl (supportOf w)

private theorem partition_perm {E : Type} (w : List E) (p : E → Bool) :
    w.Perm (w.filter (fun i => !p i)++w.filter p) := by
  have lift (a : E) (v w : List E) : (a::(v++w)).Perm (v++a::w) := by
    induction v with
    | nil => rfl
    | cons b v ih => exact (List.Perm.swap b a (v++w)).trans (.cons b ih)
  induction w with
  | nil => rfl
  | cons a as ih =>
    cases h : p a with
    | false => simpa [List.filter_cons,h] using List.Perm.cons a ih
    | true =>
      simpa [List.filter_cons,h] using (List.Perm.cons a ih).trans
        (lift a (as.filter fun i => !p i) (as.filter p))

open Papers.FaceQuotientBoundary

theorem straightening_terms (w : List (Fin n))
    (unique : w.Nodup) (ind : Independent cl (supportOf w))
    (broken : ContainsBrokenCircuit cl (supportOf w)) :
    ∃ T : WordSum (Fin n), SameClass (circuitWord cl) [(1,w)] T ∧
      ∀ c v, (c,v)∈T → v.Nodup ∧ Independent cl (supportOf v) ∧
        SameSpan cl (supportOf w) (supportOf v) ∧
        (v.map Fin.val).sum < (w.map Fin.val).sum := by
  obtain ⟨C,a,hC,ha,upper⟩ := broken
  have sub : Included («omit» C a) (supportOf w) := by
    intro i hi
    have b := upper i hi
    simp only [Selected,above,Bool.and_eq_true,decide_eq_true_eq] at b
    exact b.1
  have no : a∉w := fun h => missing_circuit_min cl ind hC ha sub
    ((supportOf_selected w a).mpr h)
  let test (e : Fin n) := «omit» C a e
  let A := w.filter (fun e => !test e)
  let B := w.filter test
  have perm : w.Perm (A++B) := partition_perm w test
  have fixed (i : Fin n) : i∈B ↔ Selected («omit» C a) i := by
    rw [List.mem_filter]
    constructor
    · exact And.right
    · intro h
      exact ⟨(supportOf_selected _ _).mp (sub i h),h⟩
  have hc : circuitWord cl (a::B) := by
    have eq : supportOf (a::B)=C := by
      funext i
      have testEq : Selected (supportOf (a::B)) i ↔ Selected C i := by
        rw [supportOf_selected,List.mem_cons,fixed,selected_omit]
        constructor
        · rintro (rfl|h)
          · exact ha
          · exact h.1
        · intro h
          by_cases key : i=a
          · exact Or.inl key
          · exact Or.inr ⟨h,key⟩
      cases h : supportOf (a::B) i <;> cases h' : C i <;> simp_all [Selected]
    simpa [circuitWord,eq] using hC
  obtain ⟨T,classes,loc⟩ := broken_circuit_step (circuit := circuitWord cl) w A B a perm hc
  refine ⟨T,classes,?_⟩
  intro c v hv
  obtain ⟨pre,e,post,eq,vEq⟩ := loc (c,v) hv
  have eB : e∈B := by rw [eq]; simp
  have eh := selected_omit.mp ((fixed e).mp eB)
  have ABnd : (A++B).Nodup := perm.nodup_iff.mp unique
  rw [eq,← List.append_assoc] at ABnd
  have xs : (A++pre++post).Nodup ∧ e∉(A++pre++post) := by
    have h := Graph.nodup_parts ABnd
    have nd := List.nodup_cons.mp h.2.1
    refine ⟨Graph.append_nd _ _ h.1 nd.2
      (fun i hi hp => h.2.2 i hi (List.mem_cons_of_mem _ hp)),?_⟩
    intro h'
    rcases List.mem_append.mp h' with h'|h'
    · exact h.2.2 e h' List.mem_cons_self
    · exact nd.1 h'
  have support : supportOf v=adjoin («omit» (supportOf w) e) a := by
    funext k
    have old : k∈w ↔ k∈(A++pre) ∨ k=e ∨ k∈post := by
      rw [perm.mem_iff,eq,← List.append_assoc,List.mem_append,List.mem_cons]
    have eq' : Selected (supportOf v) k ↔
        Selected (adjoin («omit» (supportOf w) e) a) k := by
      rw [supportOf_selected,selected_adjoin,selected_omit,supportOf_selected,vEq]
      simp only [List.mem_append,List.mem_cons]
      by_cases ke : k=e
      · subst k
        have out := xs.2
        simp only [List.mem_append,not_or] at out
        simp_all [eq_comm]
      · rw [old]
        simp [ke,List.mem_append,or_left_comm,or_comm,or_assoc]
    cases s : supportOf v k <;> cases t : adjoin («omit» (supportOf w) e) a k <;>
      simp_all [Selected]
  have vnd : v.Nodup := by
    have eqv : v.Perm (a::(A++pre++post)) := by
      rw [vEq]
      exact (List.Perm.middle A (pre++post) a).symm.trans
        (by simpa only [List.append_assoc] using List.Perm.refl (a::(A++pre++post)))
    apply eqv.nodup_iff.mpr
    refine List.nodup_cons.mpr ⟨?_,xs.1⟩
    intro ina
    apply no
    apply perm.mem_iff.mpr
    rw [eq,← List.append_assoc]
    rcases List.mem_append.mp ina with h | h
    · exact List.mem_append.mpr (.inl h)
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))
  have newInd : Independent cl (supportOf v) := by
    rw [support]
    exact circuit_exchange_independent cl ind hC ha eh.1 (Ne.symm eh.2) sub
      (fun h => no ((supportOf_selected w a).mp h))
  have same : SameSpan cl (supportOf w) (supportOf v) := by
    rw [support]
    exact circuit_exchange_span cl hC ha eh.1 (Ne.symm eh.2) sub
      (fun h => no ((supportOf_selected w a).mp h))
  have lt : a.val<e.val := by
    have h := upper e ((fixed e).mp eB)
    simpa [Selected,above,Bool.and_eq_true] using (show decide (a<e)=true from
      (Bool.and_eq_true.mp h).2)
  have rwSum : (w.map Fin.val).sum=((A++B).map Fin.val).sum := (perm.map _).sum_eq
  refine ⟨vnd,newInd,same,?_⟩
  rw [rwSum,eq,vEq]
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

private theorem eval_append_words {E : Type} (a b : WordSum E) (f : List E → Int) :
    evaluate (a++b) f=evaluate a f+evaluate b f := by
  simp [evaluate,List.map_append,List.sum_append]

private theorem eval_word_expansion (circuit : List (Fin n) → Prop)
    (T : WordSum (Fin n)) (terms : (Int × List (Fin n)) → WordSum (Fin n))
    (classes : ∀ t∈T, SameClass circuit [(1,t.2)] (terms t)) :
    SameClass circuit T (T.flatMap fun t => embedWords (terms t) t.1 [] []) := by
  intro f hf
  induction T with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,eval_append_words,evaluate_embedWords]
    simp only [List.nil_append,List.append_nil]
    have word := classes t List.mem_cons_self f hf
    simp only [evaluate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero]
      at word
    change t.1*f t.2+evaluate ts f =
      t.1 * evaluate (terms t) f+evaluate (ts.flatMap _) f
    rw [word,ih (fun x hx => classes x (List.mem_cons_of_mem _ hx))]

/-- Complete rank-sum induction expressing every independent word
as an integral combination of NBC words in its own span. -/
theorem nbc_expansion (w : List (Fin n)) (nd : w.Nodup)
    (ind : Independent cl (supportOf w)) :
    ∃ T : WordSum (Fin n), SameClass (circuitWord cl) [(1,w)] T ∧
      ∀ c v, (c,v)∈T → v.Nodup ∧ nbcWord cl v ∧ SameSpan cl (supportOf w) (supportOf v) := by
  classical
  let size (w : List (Fin n)) := (w.map Fin.val).sum
  have bounded (k : ℕ) (w : List (Fin n)) (sizeEq : size w=k)
      (nd : w.Nodup) (ind : Independent cl (supportOf w)) :
      ∃ T : WordSum (Fin n), SameClass (circuitWord cl) [(1,w)] T ∧
        ∀ c v, (c,v)∈T → v.Nodup ∧ nbcWord cl v ∧ SameSpan cl (supportOf w) (supportOf v) := by
    induction k using Nat.strong_induction_on generalizing w with
    | h k ih =>
      by_cases b : ContainsBrokenCircuit cl (supportOf w)
      · obtain ⟨T,classes,properties⟩ := straightening_terms cl w nd ind b
        have chooseT (t : {t : Int × List (Fin n) // t∈T}) :
            ∃ U : WordSum (Fin n), SameClass (circuitWord cl) [(1,t.val.2)] U ∧
              ∀ c v, (c,v)∈U → v.Nodup ∧ nbcWord cl v ∧
                SameSpan cl (supportOf t.val.2) (supportOf v) := by
          obtain ⟨nd,ind,_,lt⟩ := properties t.val.1 t.val.2 t.property
          have h : size t.val.2<k := sizeEq ▸ lt
          exact ih _ h _ rfl nd ind
        let terms (t : Int × List (Fin n)) :=
          if h : t∈T then (chooseT ⟨t,h⟩).choose else []
        have info (t : Int × List (Fin n)) (ht : t∈T) :
            SameClass (circuitWord cl) [(1,t.2)] (terms t) ∧
              ∀ c v, (c,v)∈terms t → v.Nodup ∧ nbcWord cl v ∧
                SameSpan cl (supportOf t.2) (supportOf v) := by
          simpa only [terms,dif_pos ht] using (chooseT ⟨t,ht⟩).choose_spec
        refine ⟨T.flatMap (fun t => embedWords (terms t) t.1 [] []),?_ ,?_⟩
        · intro f hf
          exact (classes f hf).trans (eval_word_expansion _ T terms (fun t ht => (info t ht).1) f hf)
        · intro c v hv
          obtain ⟨t,ht,inside⟩ := List.mem_flatMap.mp hv
          obtain ⟨u,hu,eq⟩ := List.mem_map.mp inside
          have uv : u.2=v := by simpa using congrArg Prod.snd eq
          have up := (info t ht).2 u.1 u.2 (by cases u; exact hu)
          obtain ⟨_,_,from,_⟩ := properties t.1 t.2 (by cases t; exact ht)
          rw [← uv]
          exact ⟨up.1,up.2.1,fun i => (from i).trans (up.2.2 i)⟩
      · refine ⟨[(1,w)],fun _ _ => rfl,?_⟩
        intro c v hv
        have eq := congrArg Prod.snd (List.mem_singleton.mp hv)
        rw [eq]
        exact ⟨nd,⟨ind,b⟩,fun _ => Iff.rfl⟩
  exact bounded (size w) w rfl nd ind

end Papers.BrokenCircuit
