import OrientationPapers.SectionStressKernel

namespace Papers.FaceQuotientBoundary

open Papers.ExteriorBoundary

variable {E : Type} [DecidableEq E]

/-- A circuit word wedges to zero in the circuit quotient. Use
its own first vertex to multiply the circuit boundary, so only
the first deletion leaves a term without a repeated vertex. -/
theorem circuit_word_zero (circuit : List E → Prop) (f : List E → Int) (hn : Descends circuit f)
    (a : E) (B A : List E) (h : circuit (a::B)) : f ((a::B)++A)=0 := by
  have zero := hn.circuit [a] (a::B) A h
  change f ((a::B)++A)-boundary B (fun J => f ((a::a::J)++A))=0 at zero
  have endZero : (fun J => f ((a::a::J)++A))=(fun _ : List E => 0) := by
    funext J
    exact hn.repeated [] a (J++A)
  rw [endZero,boundary_zero,Int.sub_zero] at zero
  exact zero

/-- Any word containing a nonempty circuit has zero class. The
proof handles arbitrary ordering and even repetitions elsewhere. -/
theorem dependent_word_zero (circuit : List E → Prop) (f : List E → Int) (hn : Descends circuit f)
    (U B : List E) (nd : B.Nodup) (nonempty : B≠[]) (h : circuit B)
    (contained : ∀ a∈B, a∈U) : f U=0 := by
  classical
  by_cases distinct : U.Nodup
  · let rest := U.filter fun a => decide (a∉B)
    have rn : rest.Nodup := distinct.filter _
    have full : (B++rest).Nodup := Papers.Graph.append_nd B rest nd rn (fun a ha hr => by
      have no : a∉B := by simpa using (List.mem_filter.mp hr).2
      exact no ha)
    have same (a : E) : a∈U ↔ a∈B++rest := by
      constructor
      · intro ha
        by_cases hb : a∈B
        · exact List.mem_append.mpr (.inl hb)
        · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨ha,by simp [hb]⟩))
      · intro ha
        exact (List.mem_append.mp ha).elim (contained a) (fun hr => (List.mem_filter.mp hr).1)
    obtain ⟨s,_,sign⟩ := permutations_oriented (circuit := circuit)
      (Papers.GraphSupportRule.perm_of_same_members U (B++rest) distinct full same)
    have z : f (B++rest)=0 := by
      cases B with
      | nil => exact False.elim (nonempty rfl)
      | cons a B => exact circuit_word_zero circuit f hn a B rest h
    simpa [z] using sign f hn [] []
  · exact alternating_zero_duplicate f hn.swap hn.repeated U distinct

/-- The full alternating deletion of a word containing a circuit
also has zero class, even when the circuit occupies a proper
subword of the extended basis. -/
theorem dependent_boundary_zero (circuit : List E → Prop) (f : List E → Int) (hn : Descends circuit f)
    (U B : List E) (nd : B.Nodup) (nonempty : B≠[]) (h : circuit B)
    (contained : ∀ a∈B, a∈U) : boundary U f=0 :=
  dependent_word_zero circuit (fun J => boundary J f) (descends_boundary circuit f hn)
    U B nd nonempty h contained

private theorem boundary_front_identity (f : List E → Int) (p : E) (B : List E) :
    boundary (p::B) f=f B-boundary B (fun J => f (p::J)) := rfl

/-- Every independent basis word containing a further column in
its cone satisfies the circuit replacement identity, once the
strict circuit in that extended word has been extracted. -/
theorem circuit_replacement_class (circuit : List E → Prop) (f : List E → Int) (hn : Descends circuit f)
    (p : E) (B T : List E) (nd : T.Nodup) (nonempty : T≠[]) (h : circuit T)
    (sub : ∀ i∈T, i∈p::B) : f B=boundary B (fun J => f (p::J)) := by
  have z := dependent_boundary_zero circuit f hn (p::B) T nd nonempty h sub
  rw [boundary_front_identity] at z
  exact Int.sub_eq_zero.mp z

end Papers.FaceQuotientBoundary
