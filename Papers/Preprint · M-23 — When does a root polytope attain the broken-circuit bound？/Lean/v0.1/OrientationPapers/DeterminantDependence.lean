import OrientationPapers.FlagEvaluation

namespace Papers.OrientedMinors

open Papers.FaceQuotientBoundary

variable {E : Type} [DecidableEq E]

def extendRow (value : (E → Int) → Int) (r : E → Int) : Option E → Int :=
  fun j => j.elim (value r) r

def replacementDet (rows : List (E → Int)) (cols : List (Option E))
    (atNew : (E → Int) → Int) : Int :=
  determinant (rows.map (extendRow atNew)) cols

theorem contract_relabel {A B : Type} [DecidableEq A] [DecidableEq B]
    (forward : A → B) (r : B → Int) (xs : List A) (f : List B → Int) :
    contract (fun i => r (forward i)) xs (fun s => f (s.map forward)) =
      contract r (xs.map forward) f := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    simp only [contract,List.map_cons,ih]

theorem determinant_relabel {A B : Type} [DecidableEq A] [DecidableEq B]
    (forward : A → B) (rows : List (B → Int)) (cols : List A) :
    determinant (rows.map (fun row i => row (forward i))) cols =
      determinant rows (cols.map forward) := by
  induction rows generalizing cols with
  | nil => cases cols <;> rfl
  | cons r rs ih => simp only [List.map_cons,determinant,ih,contract_relabel]

private theorem replacementDet_absent (rows : List (E → Int)) (cols : List (Option E))
    (no : none∉cols) (f g : (E → Int) → Int) :
    replacementDet rows cols f=replacementDet rows cols g := by
  induction rows generalizing cols with
  | nil => rfl
  | cons r rs ih =>
    have aux (L : List (Option E)) (no : none∉L) (p : List (Option E)) (pno : none∉p) :
        contract (extendRow f r) L (fun s => replacementDet rs (p++s) f) =
          contract (extendRow g r) L (fun s => replacementDet rs (p++s) g) := by
      induction L generalizing p with
      | nil => rfl
      | cons j js step =>
        have jn : j≠none := fun h => no (h.symm ▸ List.mem_cons_self)
        have tail : none∉js := fun h => no (List.mem_cons_of_mem _ h)
        have hn : none∉p++js := by simp [pno,tail]
        have qn : none∉p++[j] := by simp [pno,Ne.symm jn]
        have e : extendRow f r j=extendRow g r j := by cases j <;> simp_all [extendRow]
        simp only [contract,e,ih _ hn f g]
        have lower := step (p++[j]) tail qn
        simpa only [List.append_assoc,List.singleton_append] using congrArg
          (fun h => extendRow g r j*replacementDet rs (p++js) g-h) lower
    exact aux cols no [] (by simp)

private theorem word_split_of_mem {A : Type} (xs : List A) (a : A) (h : a∈xs) :
    ∃ p q, xs=p++a::q := by
  induction xs with
  | nil => simp at h
  | cons t xs ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact ⟨[],xs,rfl⟩
    · obtain ⟨p,q,eq⟩ := ih tail
      exact ⟨t::p,q,by simp [eq]⟩

private theorem omit_nodup {A : Type} (p q : List A) (i : A) (nd : (p++i::q).Nodup) :
    (p++q).Nodup ∧ i∉p++q := by
  have h := Papers.Graph.nodup_parts nd
  obtain ⟨no,ndQ⟩ := List.nodup_cons.mp h.2.1
  refine ⟨Papers.Graph.append_nd _ _ h.1 ndQ
    (fun a ha hx => h.2.2 a ha (List.mem_cons_of_mem _ hx)),?_⟩
  intro hi
  rcases List.mem_append.mp hi with inP | inQ
  · exact h.2.2 i inP List.mem_cons_self
  · exact no inQ

/-- Multilinearity in a single designated column. All other
columns are fixed. The proof is the actual Laplace expansion,
with separate terms according to whether the designated column
is deleted. -/
theorem replacementDet_linear (rows : List (E → Int)) (cols : List (Option E))
    (nd : cols.Nodup) (present : none∈cols)
    (a b : Int) (f g : (E → Int) → Int) :
    replacementDet rows cols (fun r => a*f r+b*g r) =
      a*replacementDet rows cols f+b*replacementDet rows cols g := by
  induction rows generalizing cols with
  | nil =>
    cases cols with
    | nil => simp at present
    | cons _ _ => simp [replacementDet,determinant]
  | cons row rows ih =>
    let h (r : E → Int) := a*f r+b*g r
    let t (v : (E → Int) → Int) := cofactor cols (replacementDet rows · v)
    have move (v : (E → Int) → Int) :
        replacementDet (row::rows) cols v =
          (cols.map fun j => t v j * extendRow v row j).sum := by
      exact laplace_cofactor _ _ nd _
    rw [move h,move f,move g]
    have eq (j : Option E) (hj : j∈cols) :
        t h j*extendRow h row j =
          a*(t f j*extendRow f row j)+b*(t g j*extendRow g row j) := by
      obtain ⟨p,q,split⟩ := word_split_of_mem cols j hj
      have nd' : (p++j::q).Nodup := split ▸ nd
      obtain ⟨subND,omitted⟩ := omit_nodup p q j nd'
      have cof (k : (E → Int) → Int) :
          t k j=(-1 : Int)^p.length*replacementDet rows (p++q) k := by
        unfold t
        rw [split,cofactor_at p q j nd']
      cases j with
      | none =>
        rw [cof h,cof f,cof g,replacementDet_absent rows (p++q) omitted h f,
          replacementDet_absent rows (p++q) omitted g f]
        simp only [extendRow,Option.elim,h,Int.mul_add]
        ring
      | some j =>
        have kept : none∈p++q := by
          rw [split,List.mem_append,List.mem_cons] at present
          rw [List.mem_append]
          exact present.elim Or.inl (fun h => Or.inr (h.resolve_left (by simp)))
        rw [cof h,cof f,cof g,ih (p++q) subND kept]
        simp only [extendRow,Option.elim,Int.mul_add,Int.add_mul]
        ring
    have sums (l : List (Option E)) (f g : Option E → Int) :
        (l.map (fun j => a*f j+b*g j)).sum=
          a*(l.map f).sum+b*(l.map g).sum := by
      induction l with
      | nil => simp
      | cons j l ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]; omega
    rw [List.map_congr_left eq,sums]

/-- Integer column dependence implies vanishing of every square
determinant on those columns. The argument replaces one column
by the given linear combination and cancels all repeated-column
terms. -/
theorem determinant_zero_of_dependence (rows : List (E → Int))
    (cols : List E) (nd : cols.Nodup) (weights : E → Int)
    (a : E) (ha : a∈cols) (wa : weights a≠0)
    (null : ∀ r∈rows, (cols.map fun x => weights x*r x).sum=0) :
    determinant rows cols=0 := by
  classical
  let mark (i : E) := if i=a then none else some i
  let coded := cols.map mark
  have inject (x y : E) (eq : mark x=mark y) : x=y := by
    by_cases x0 : x=a <;> by_cases y0 : y=a <;> simp_all [mark]
  have ndCode := Papers.Graph.nodup_map inject cols nd
  have existsNew : none∈coded := List.mem_map.mpr ⟨a,ha,by simp [mark]⟩
  let F (r : E → Int) := (cols.map fun x => weights x*r x).sum
  have sum_det (L : List E) :
      replacementDet rows coded (fun r => (L.map fun x => weights x*r x).sum) =
        (L.map fun x => weights x*replacementDet rows coded (fun r => r x)).sum := by
    induction L with
    | nil =>
      have alt := replacementDet_linear rows coded ndCode existsNew 0 0
        (fun _ => 0) (fun _ => 0)
      simpa only [Int.zero_mul,Int.zero_add,List.map_nil,List.sum_nil] using alt
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [show (fun r => weights x*r x+(xs.map fun y => weights y*r y).sum) =
        (fun r => weights x*r x+1*(xs.map fun y => weights y*r y).sum) by
          funext r; rw [Int.one_mul],
        replacementDet_linear rows coded ndCode existsNew,ih,Int.one_mul]
  have zero : replacementDet rows coded F=0 := by
    unfold replacementDet
    obtain ⟨p,q,eq⟩ := word_split_of_mem coded none existsNew
    rw [eq]
    apply determinant_zero_column
    rintro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact null s hs
  have same (x : E) :
      replacementDet rows coded (fun r => r x)=determinant rows (coded.map (fun j => j.getD x)) := by
    simpa [replacementDet,extendRow,Option.getD] using
      determinant_relabel (fun j : Option E => j.getD x) rows coded
  have keep : coded.map (fun j => j.getD a)=cols := by
    simp only [coded,List.map_map]
    trans cols.map id
    · apply List.map_congr_left
      intro j hj
      by_cases e : j=a <;> simp [mark,e]
    · simp
  have repeated (j : E) (hj : j∈cols) (ne : j≠a) :
      ¬ (coded.map (fun k => k.getD j)).Nodup := by
    intro nd'
    have h := List.inj_on_of_nodup_map (by simpa [coded,List.map_map] using nd') ha hj
    exact ne (h (by simp [mark,ne,Function.comp_def])).symm
  have eq (j : E) (hj : j∈cols) :
      weights j*replacementDet rows coded (fun r => r j) =
        RadonSupport.delta a (weights a) j*determinant rows cols := by
    by_cases e : j=a
    · subst j
      rw [same,keep]
      simp [RadonSupport.delta]
    · have alt := determinant_alternating rows
      have z := alternating_zero_duplicate _ alt.1 alt.2 _ (repeated j hj e)
      simp [same,z,RadonSupport.delta,e]
  have sum := sum_det cols
  change replacementDet rows coded F=_ at sum
  rw [zero,List.map_congr_left eq] at sum
  change 0=RadonSupport.evaluation cols (fun (_ : E) (_ : Nat) => determinant rows cols)
    (RadonSupport.delta a (weights a)) 0 at sum
  rw [RadonSupport.evaluation_single cols nd _ a ha] at sum
  exact (Int.mul_eq_zero.mp sum.symm).resolve_left wa

open Papers.RadonSupport

private theorem evaluation_delete_zero (p q : List E) (a : E) (C : E → Nat → Int)
    (w : E → Int) (zero : w a=0) (k : Nat) :
    evaluation (p++a::q) C w k=evaluation (p++q) C w k := by
  simp [evaluation,List.map_append,List.sum_append,zero]

/-- A nonzero maximal minor determines the whole kernel on the
selected rows. The proof cancels the deleted coefficient, then uses
vanishing of the same square determinant on a dependence. -/
theorem maximal_minor_kernel (labels : List E) (C : E → Nat → Int)
    (rows : List Nat) (nd : labels.Nodup) (a : E) (ha : a∈labels)
    (minor : cofactor labels (determinant (rows.map fun k i => C i k)) a≠0)
    (x y : E → Int) (xs : Supported labels x) (ys : Supported labels y)
    (xn : ∀ k∈rows, evaluation labels C x k=0)
    (yn : ∀ k∈rows, evaluation labels C y k=0) :
    ∀ i, x a*y i=y a*x i := by
  obtain ⟨p,q,form⟩ := word_split_of_mem labels a ha
  have nd' : (p++a::q).Nodup := form ▸ nd
  obtain ⟨rest,noA⟩ := omit_nodup p q a nd'
  have det_ne : determinant (rows.map fun k i => C i k) (p++q)≠0 := by
    intro z
    rw [form,cofactor_at p q a nd',z,Int.mul_zero] at minor
    exact minor rfl
  let w (i : E) := x a*y i-y a*x i
  have wa : w a=0 := by simp [w,Int.mul_comm]
  have wn (k : Nat) (hk : k∈rows) : evaluation labels C w k=0 := by
    rw [evaluation_combine,xn k hk,yn k hk,Int.mul_zero,Int.mul_zero,Int.sub_zero]
  intro i
  suffices w i=0 by omega
  by_cases hi : i∈p++q
  · by_contra hn
    apply det_ne
    apply determinant_zero_of_dependence _ (p++q) rest w i hi hn
    intro r hr
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    change evaluation (p++q) C w k=0
    rw [← evaluation_delete_zero p q a C w wa,← form]
    exact wn k hk
  · by_cases ia : i=a
    · rwa [ia]
    · have no : i∉labels := by
        rw [form,List.mem_append,List.mem_cons]
        simp [ia]
        simpa only [List.mem_append] using hi
      simp [w,xs i no,ys i no]

theorem maximal_minor_unique_relation (labels : List E) (C : E → Nat → Int)
    (rows : List Nat) (nd : labels.Nodup)
    (a : E) (ha : a∈labels)
    (minor : cofactor labels (determinant (rows.map fun k i => C i k)) a≠0)
    (w : E → Int) (ws : Supported labels w) (wn : ∀ k∈rows, evaluation labels C w k=0) :
    ∀ u, Supported labels u → (∀ k∈rows, evaluation labels C u k=0) →
      ∀ i j, w i*u j=w j*u i := by
  let v := cofactor labels (determinant (rows.map fun k i => C i k))
  have vs : Supported labels v := cofactor_supported _ _
  have vn := signed_minors_kernel C rows labels nd
  intro u us un i j
  have wi := maximal_minor_kernel labels C rows nd a ha minor v w vs ws vn wn i
  have wj := maximal_minor_kernel labels C rows nd a ha minor v w vs ws vn wn j
  have ui := maximal_minor_kernel labels C rows nd a ha minor v u vs us vn un i
  have uj := maximal_minor_kernel labels C rows nd a ha minor v u vs us vn un j
  have mul (i j : E) (hw : v a*w i=w a*v i) (hu : v a*u j=u a*v j) :
      (v a*v a)*(w i*u j)=(w a*u a)*(v i*v j) := by
    rw [show (v a*v a)*(w i*u j)=(v a*w i)*(v a*u j) by ac_rfl,hw,hu]
    ac_rfl
  have eq : (v a*v a)*(w i*u j)=(v a*v a)*(w j*u i) := by
    rw [mul i j wi uj,mul j i wj ui,Int.mul_comm (v i) (v j)]
  have nz : v a*v a≠0 := fun h => (Int.mul_eq_zero.mp h).elim minor minor
  have zero : (v a*v a)*(w i*u j-w j*u i)=0 := by rw [Int.mul_sub,eq,Int.sub_self]
  have h := (Int.mul_eq_zero.mp zero).resolve_left nz
  omega

end Papers.OrientedMinors
