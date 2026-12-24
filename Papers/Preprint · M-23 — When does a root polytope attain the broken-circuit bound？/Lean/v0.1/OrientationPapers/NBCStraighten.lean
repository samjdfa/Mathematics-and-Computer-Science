import OrientationPapers.Circuits
import OrientationPapers.FaceQuotientBoundary

namespace Papers.BrokenCircuit

variable {n : ℕ} (cl : SpanRules n)

def SameSpan (s t : Mask n) : Prop := ∀ i, cl.spans s i ↔ cl.spans t i

/-- Replacing a broken-circuit member by its least label preserves
the entire span, including when other independent labels are
present in the face. -/
theorem circuit_exchange_span {S C : Mask n} {a b : Fin n}
    (circ : Circuit cl C) (ca : Selected C a) (cb : Selected C b)
    (ab : a≠b) (sub : Included («omit» C a) S) (absent : ¬Selected S a) :
    SameSpan cl S (adjoin («omit» S b) a) := by
  let T := adjoin («omit» S b) a
  have bs : Selected S b := sub b (selected_omit.mpr ⟨cb,Ne.symm ab⟩)
  have addB : Included S (adjoin T b) := by
    intro i hi
    by_cases ib : i=b
    · exact selected_adjoin.mpr (.inr ib)
    · exact selected_adjoin.mpr (.inl (selected_adjoin.mpr (.inl (selected_omit.mpr ⟨hi,ib⟩))))
  have addA : Included T (adjoin S a) := by
    intro i hi
    rcases selected_adjoin.mp hi with h|h
    · exact selected_adjoin.mpr (.inl (selected_omit.mp h).1)
    · exact selected_adjoin.mpr (.inr h)
  have spanA : cl.spans S a := cl.mono sub (circuit_spans_omitted cl circ ca)
  have includeB : Included («omit» C b) T := by
    intro i hi
    have h := selected_omit.mp hi
    by_cases ia : i=a
    · exact selected_adjoin.mpr (.inr ia)
    · exact selected_adjoin.mpr (.inl (selected_omit.mpr
        ⟨sub i (selected_omit.mpr ⟨h.1,ia⟩),h.2⟩))
  have spanB : cl.spans T b := cl.mono includeB (circuit_spans_omitted cl circ cb)
  intro i
  exact ⟨fun h => cl.cut spanB (cl.mono addB h),fun h => cl.cut spanA (cl.mono addA h)⟩

theorem missing_circuit_min {S C : Mask n} {a : Fin n}
    (ind : Independent cl S) (circ : Circuit cl C)
    (ca : Selected C a) (sub : Included («omit» C a) S) :
    ¬Selected S a := by
  intro hi
  apply ind a hi
  apply cl.mono _ (circuit_spans_omitted cl circ ca)
  intro i hh
  exact selected_omit.mpr ⟨sub i hh,(selected_omit.mp hh).2⟩

end Papers.BrokenCircuit

namespace Papers.FaceQuotientBoundary

open Papers.ExteriorBoundary

variable {E : Type} {circuit : List E → Prop}

theorem permutations_oriented {xs ys : List E} (perm : xs.Perm ys) :
    ∃ σ : Int, σ*σ=1 ∧ ∀ f, Descends circuit f →
      ∀ p q, f (p++xs++q)=σ*f (p++ys++q) := by
  induction perm with
  | nil => exact ⟨1,by simp,by intros; simp⟩
  | cons a same ih =>
    obtain ⟨σ,sq,h⟩ := ih
    exact ⟨σ,sq,fun f hf p q => by simpa [List.append_assoc] using h f hf (p++[a]) q⟩
  | swap a b s =>
    refine ⟨-1,by decide,fun f hf p q => ?_⟩
    have h := hf.swap p b a (s++q)
    simp only [List.append_assoc,List.cons_append,Int.neg_one_mul] at *
    omega
  | trans p q ih ip =>
    obtain ⟨σ,hσ,A⟩ := ih
    obtain ⟨τ,hτ,B⟩ := ip
    exact ⟨σ*τ,by
      rw [show (σ*τ)*(σ*τ)=(σ*σ)*(τ*τ) by ac_rfl,hσ,hτ,Int.one_mul],
      fun f hf u v => by rw [A f hf u v,B f hf u v,Int.mul_assoc]⟩

def embedWords (T : WordSum E) (c : Int) (left right : List E) : WordSum E :=
  T.map fun x => (c*x.1,left++x.2++right)

theorem evaluate_embedWords (xs : WordSum E) (f : List E → Int) (c : Int) (p q : List E) :
    evaluate (embedWords xs c p q) f=c*evaluate xs (fun w => f (p++w++q)) := by
  induction xs with
  | nil => simp [evaluate,embedWords]
  | cons a as ih =>
    simp only [evaluate,embedWords,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc]
    have h := ih
    simp only [evaluate,embedWords] at h
    rw [h]

theorem deleteWord_has_omission (w : List E) (a : Int) (t : Int × List E)
    (h : t∈deleteWord a w) :
    ∃ pre x post, w=pre++x::post ∧ t.2=pre++post := by
  induction w generalizing a t with
  | nil => simp [deleteWord] at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact ⟨[],x,xs,rfl,rfl⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp tail
      obtain ⟨p,b,q,h₁,h₂⟩ := ih (-a) u hu
      exact ⟨x::p,b,q,by simp [h₁],by simp [h₂]⟩

/-- One exact signed broken-circuit substitution in the
Orlik–Solomon relations, preserving the original order sign. -/
theorem broken_circuit_step (word A B : List E) (small : E)
    (perm : word.Perm (A++B)) (circ : circuit (small::B)) :
    ∃ T : WordSum E, SameClass circuit [(1,word)] T ∧
      ∀ t∈T, ∃ pre e post, B=pre++e::post ∧ t.2=A++small::(pre++post) := by
  obtain ⟨σ,_,sign⟩ := permutations_oriented (circuit := circuit) perm
  let T := embedWords (deleteWord 1 B) σ (A++[small]) []
  refine ⟨T,?_ ,?_⟩
  · intro f hf
    have relation := hf.circuit A (small::B) [] circ
    have expansion : f (A++B)=boundary B (fun J => f ((A++[small])++J)) := by
      simp only [boundary,List.append_nil,List.append_assoc,List.singleton_append] at relation ⊢
      omega
    simp only [evaluate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero]
    change f word=evaluate T f
    have sp : f word=σ*f (A++B) := by simpa using sign f hf [] []
    rw [sp,expansion,evaluate_embedWords,evaluate_deleteWord]
    simp
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨p,e,q,«omit»,rest⟩ := deleteWord_has_omission B 1 u hu
    exact ⟨p,e,q,«omit»,by simp [rest,List.append_assoc]⟩

theorem broken_circuit_step_decreases (word A B : List E) (small : E) (rank : E → Nat)
    (perm : word.Perm (A++B)) (circ : circuit (small::B))
    (least : ∀ e∈B, rank small<rank e) :
    ∃ T : WordSum E, SameClass circuit [(1,word)] T ∧
      ∀ t∈T, (t.2.map rank).sum<(word.map rank).sum := by
  obtain ⟨T,classes,loc⟩ := broken_circuit_step word A B small perm circ
  refine ⟨T,classes,?_⟩
  intro ⟨a,w⟩ hw
  obtain ⟨p,k,q,hs,here⟩ := loc (a,w) hw
  have rankSum : (word.map rank).sum=((A++B).map rank).sum := (perm.map rank).sum_eq
  have lt := least k (by rw [hs]; simp)
  rw [here,rankSum,hs]
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

end Papers.FaceQuotientBoundary
