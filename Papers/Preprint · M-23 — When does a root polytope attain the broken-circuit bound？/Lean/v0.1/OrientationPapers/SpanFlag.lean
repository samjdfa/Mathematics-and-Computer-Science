import OrientationPapers.FlagEvaluation

namespace Papers.BrokenCircuit

variable {n : ℕ} (cl : SpanRules n)

theorem support_cons (a : Fin n) (w : List (Fin n)) :
    supportOf (a::w)=adjoin (supportOf w) a := by
  funext i
  have h : Selected (supportOf (a::w)) i ↔ Selected (adjoin (supportOf w) a) i := by
    rw [selected_adjoin,supportOf_selected,supportOf_selected,List.mem_cons,or_comm]
  cases e : supportOf (a::w) i <;> cases t : adjoin (supportOf w) a i <;> simp_all [Selected]

theorem span_substitute_labels {S T : Mask n} {i : Fin n}
    (cover : ∀ j, Selected S j → cl.spans T j) (spans : cl.spans S i) : cl.spans T i := by
  have aux (L : List (Fin n)) (T : Mask n)
      (good : ∀ j∈L, cl.spans T j) (h : cl.spans (supportOf (L++(List.finRange n).filter T)) i) :
      cl.spans T i := by
    induction L generalizing T with
    | nil =>
      apply cl.mono _ h
      intro j hj
      have h := (supportOf_selected _ _).mp hj
      exact (List.mem_filter.mp h).2
    | cons a L ih =>
      have earlier : cl.spans T a := good a List.mem_cons_self
      apply cl.cut earlier
      apply ih (adjoin T a)
      · intro j hj
        exact cl.mono (fun z hz => selected_adjoin.mpr (.inl hz))
          (good j (List.mem_cons_of_mem _ hj))
      · apply cl.mono _ h
        intro j hj
        have jm := (supportOf_selected _ _).mp hj
        rcases List.mem_cons.mp jm with e | r
        · subst j
          exact (supportOf_selected _ _).mpr (List.mem_append.mpr (.inr
            (List.mem_filter.mpr ⟨Graph.fin_mem _ _,selected_adjoin.mpr (.inr rfl)⟩)))
        · rcases List.mem_append.mp r with hl | ht
          · exact (supportOf_selected _ _).mpr (List.mem_append.mpr (.inl hl))
          · exact (supportOf_selected _ _).mpr (List.mem_append.mpr (.inr (List.mem_filter.mpr
              ⟨Graph.fin_mem _ _,selected_adjoin.mpr (.inl (List.mem_filter.mp ht).2)⟩)))
  let L := (List.finRange n).filter S
  apply aux L T
  · exact fun j hj => cover j (List.mem_filter.mp hj).2
  · apply cl.mono _ spans
    intro j hj
    exact (supportOf_selected _ _).mpr (List.mem_append.mpr (.inl
      (List.mem_filter.mpr ⟨Graph.fin_mem _ _,hj⟩)))

def flagLayer (cl : SpanRules n) (empty : ∀ i, ¬cl.spans (supportOf []) i) :
    List (Fin n) → Fin n → Option ℕ
  | [],_ => none
  | a::w,i => by
    classical
    exact match flagLayer cl empty w i with
      | some k => some (k+1)
      | none => if cl.spans (supportOf (a::w)) i then some 0 else none

theorem flagLayer_none_iff (empty : ∀ i, ¬cl.spans (supportOf []) i)
    (w : List (Fin n)) (i : Fin n) :
    flagLayer cl empty w i=none ↔ ¬cl.spans (supportOf w) i := by
  classical
  induction w with
  | nil => simp [flagLayer,empty]
  | cons a w ih =>
    have mono : Included (supportOf w) (supportOf (a::w)) :=
      fun i hi => (supportOf_selected _ _).mpr (List.mem_cons_of_mem _ ((supportOf_selected _ _).mp hi))
    cases h : flagLayer cl empty w i with
    | none => simp [flagLayer,h]
    | some k =>
      have inSpan : cl.spans (supportOf w) i := by
        by_contra no
        have h' := ih.mpr no
        simp [h] at h'
      simp [flagLayer,h,cl.mono mono inSpan]

theorem flagLayer_spec (empty : ∀ i, ¬cl.spans (supportOf []) i)
    (w : List (Fin n)) (i : Fin n) (k : ℕ)
    (layer : flagLayer cl empty w i=some k) :
    k<w.length ∧ cl.spans (supportOf (w.drop k)) i ∧
      ¬cl.spans (supportOf (w.drop (k+1))) i := by
  classical
  induction w generalizing k with
  | nil => simp [flagLayer] at layer
  | cons a w ih =>
    cases h : flagLayer cl empty w i with
    | none =>
      by_cases yes : cl.spans (supportOf (a::w)) i
      · have eq : k=0 := by simpa [flagLayer,h,yes,eq_comm] using layer
        subst k
        exact ⟨by simp,yes,(flagLayer_none_iff cl empty w i).mp h⟩
      · simp [flagLayer,h,yes] at layer
    | some m =>
      have eq : m+1=k := by simpa [flagLayer,h] using layer
      subst k
      have hs := ih m h
      simpa using hs

private theorem drop_inclusion (w : List (Fin n)) {j k : ℕ} (le : j≤k) :
    Included (supportOf (w.drop k)) (supportOf (w.drop j)) := by
  intro a ha
  apply (supportOf_selected _ _).mpr
  have mem := (supportOf_selected _ _).mp ha
  have eq : w.drop k=(w.drop j).drop (k-j) := by rw [List.drop_drop]; congr 1; omega
  rw [eq] at mem
  exact List.mem_of_mem_drop mem

/-- Each circuit repeats a flag layer. A sole outside label
cannot be spanned by the labels inside; otherwise the shallowest
occupied layer contains at least two circuit members. -/
theorem flagLayer_circuit_collision (empty : ∀ i, ¬cl.spans (supportOf []) i)
    (w B : List (Fin n)) (circ : circuitWord cl B) :
    ¬ (B.map (flagLayer cl empty w)).Nodup := by
  classical
  have hi : B≠[] := by
    intro eq
    subst B
    exact circ.1 (fun i h => by simp at h)
  intro nd
  have injective (a b : Fin n) (ha : a∈B) (hb : b∈B) (same : flagLayer cl empty w a=
      flagLayer cl empty w b) : a=b := by
    first exact List.inj_on_of_nodup_map nd ha hb same
    exact?
  by_cases missing : ∃ i∈B, flagLayer cl empty w i=none
  · obtain ⟨i,hi,none⟩ := missing
    have spans : cl.spans (supportOf w) i := by
      apply span_substitute_labels cl _ (circuit_spans_omitted cl circ
        ((supportOf_selected B i).mpr hi))
      intro j hj
      obtain ⟨hb,ne⟩ := selected_omit.mp hj
      by_contra no
      have same := (flagLayer_none_iff cl empty w j).mpr no
      exact ne (injective j i ((supportOf_selected _ _).mp hb) hi (same.trans none.symm))
    exact ((flagLayer_none_iff cl empty w i).mp none) spans
  · have some (i : Fin n) (hi : i∈B) : ∃ k, flagLayer cl empty w i=some k := by
      cases h : flagLayer cl empty w i with
      | none => exact False.elim (missing ⟨i,hi,h⟩)
      | some k => exact ⟨k,rfl⟩
    have inhabited : ∃ k, ∃ i∈B, flagLayer cl empty w i=some k := by
      cases h : B with
      | nil => exact False.elim (hi h)
      | cons a as =>
        have ha : a∈B := by simp [h]
        obtain ⟨k,hk⟩ := some a ha
        exact ⟨k,a,ha,hk⟩
    obtain ⟨a,ha,atMin⟩ := Nat.find_spec inhabited
    let k := Nat.find inhabited
    have fst := flagLayer_spec cl empty w a k atMin
    have span : cl.spans (supportOf (w.drop (k+1))) a := by
      apply span_substitute_labels cl _ (circuit_spans_omitted cl circ ((supportOf_selected _ _).mpr ha))
      intro b hb
      have h := selected_omit.mp hb
      obtain ⟨j,lj⟩ := some b ((supportOf_selected _ _).mp h.1)
      have le : k≤j := Nat.find_min' inhabited ⟨b,(supportOf_selected _ _).mp h.1,lj⟩
      have strict : k+1≤j := by
        by_contra! h'
        have eq : j=k := by omega
        exact h.2 (injective b a ((supportOf_selected _ _).mp h.1) ha (by rw [lj,eq,atMin]))
      exact cl.mono (drop_inclusion w strict) (flagLayer_spec cl empty w b j lj).2.1
    exact fst.2.2 span

/-- The smallest label of an NBC word is the smallest column in
its span. Otherwise the smaller column exhibits a broken circuit. -/
theorem nbc_flat_least {a i : Fin n} {w : List (Fin n)}
    (ord : (a::w).Pairwise (·<·)) (nbc : nbcWord cl (a::w))
    (span : cl.spans (supportOf (a::w)) i) : a≤i := by
  by_contra! lower
  have eq : above (supportOf (a::w)) i=supportOf (a::w) := by
    funext j
    by_cases h : j∈a::w
    · have ij : i<j := by
        rcases List.mem_cons.mp h with rfl | mem
        · exact lower
        · exact lower.trans ((List.pairwise_cons.mp ord).1 j mem)
      simp [above,supportOf,h,ij]
    · simp [above,supportOf,h]
  have witness : ∃ j, cl.spans (above (supportOf (a::w)) j) j := ⟨i,by rw [eq]; exact span⟩
  exact nbc.2 ((eligible_iff_contains_broken cl _).mp witness)

end Papers.BrokenCircuit
