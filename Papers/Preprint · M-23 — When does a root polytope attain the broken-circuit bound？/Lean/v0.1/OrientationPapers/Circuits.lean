import OrientationPapers.Cancellation

namespace Papers.BrokenCircuit

def Selected (s : Mask n) (i : Fin n) : Prop := s i = true

def Included (s t : Mask n) : Prop := ∀ i, Selected s i → Selected t i

def «omit» (s : Mask n) (i : Fin n) : Mask n :=
  fun j => if j = i then false else s j

def adjoin (s : Mask n) (i : Fin n) : Mask n :=
  fun j => if j = i then true else s j

@[simp] theorem selected_omit {s : Mask n} {i j : Fin n} :
    Selected («omit» s i) j ↔ Selected s j ∧ j ≠ i := by
  by_cases eq : j = i <;> simp [Selected, «omit», eq]

@[simp] theorem selected_adjoin {s : Mask n} {i j : Fin n} :
    Selected (adjoin s i) j ↔ Selected s j ∨ j = i := by
  by_cases eq : j = i <;> simp [Selected, adjoin, eq]

theorem included_omit (s : Mask n) (i : Fin n) : Included («omit» s i) s :=
  fun _ hj => (selected_omit.mp hj).1

theorem adjoin_omit (s : Mask n) (i : Fin n) (hi : Selected s i) :
    adjoin («omit» s i) i = s := by
  funext j
  by_cases eq : j = i
  · subst j
    simpa [adjoin] using (show s i = true from hi).symm
  · simp [adjoin, «omit», eq]

theorem omit_adjoin (s : Mask n) (i : Fin n) (hi : ¬ Selected s i) :
    «omit» (adjoin s i) i = s := by
  funext j
  by_cases eq : j = i
  · subst j
    have h : s i = false := by cases val : s i <;> simp_all [Selected]
    simp [«omit», h]
  · simp [«omit», adjoin, eq]

/-- Closure computations used in the NBC criterion. The exchange field is
the usual one-element span exchange implication. -/
structure SpanRules (n : Nat) where
  spans : Mask n → Fin n → Prop
  mono : ∀ {s t i}, Included s t → spans s i → spans t i
  cut : ∀ {s i j}, spans s i → spans (adjoin s i) j → spans s j
  exchange : ∀ {s i j}, ¬ spans s i → spans (adjoin s j) i → spans (adjoin s i) j

variable (cl : SpanRules n)

def Independent (s : Mask n) : Prop :=
  ∀ i, Selected s i → ¬ cl.spans («omit» s i) i

def Circuit (s : Mask n) : Prop :=
  (¬ Independent cl s) ∧ ∀ i, Selected s i → Independent cl («omit» s i)

def ContainsBrokenCircuit (s : Mask n) : Prop :=
  ∃ c i, Circuit cl c ∧ Selected c i ∧ Included («omit» c i) (above s i)

theorem circuit_spans_omitted {c : Mask n} (hc : Circuit cl c)
    {i : Fin n} (hi : Selected c i) : cl.spans («omit» c i) i := by
  classical
  obtain ⟨j, hj, dep⟩ : ∃ j, Selected c j ∧ cl.spans («omit» c j) j := by
    apply Classical.byContradiction
    intro h
    exact hc.1 (fun j hj dep => h ⟨j, hj, dep⟩)
  by_cases eq : j = i
  · simpa [eq] using dep
  have hj' : Selected («omit» c i) j := selected_omit.mpr ⟨hj, eq⟩
  let small := «omit» («omit» c i) j
  have notDep : ¬ cl.spans small j := hc.2 i hi j hj'
  have adjoinsI : Included («omit» c j) (adjoin small i) := by
    intro k hk
    obtain ⟨mem, ne⟩ := selected_omit.mp hk
    by_cases ki : k = i
    · exact selected_adjoin.mpr (.inr ki)
    · exact selected_adjoin.mpr (.inl (selected_omit.mpr ⟨selected_omit.mpr ⟨mem, ki⟩, ne⟩))
  apply cl.mono _ (cl.exchange notDep (cl.mono adjoinsI dep))
  intro k hk
  rcases selected_adjoin.mp hk with hk | rfl
  · exact (selected_omit.mp hk).1
  · exact hj'

/-- A minimal spanning support disjoint from the spanned label gives
a circuit by adjoining that label. -/
theorem circuit_of_minimal_support {s : Mask n} {i : Fin n}
    (hi : ¬ Selected s i) (span : cl.spans s i)
    (essential : ∀ j, Selected s j → ¬ cl.spans («omit» s j) i) :
    Circuit cl (adjoin s i) := by
  have ind : Independent cl s := by
    intro j hj dep
    apply essential j hj
    apply cl.cut dep
    simpa only [adjoin_omit s j hj] using span
  refine ⟨?_, ?_⟩
  · intro h
    apply h i (selected_adjoin.mpr (.inr rfl))
    simpa only [omit_adjoin s i hi] using span
  · intro j hj
    by_cases eq : j = i
    · subst j; simpa only [omit_adjoin s i hi] using ind
    have hjs : Selected s j := (selected_adjoin.mp hj).resolve_right eq
    intro k hk dep
    obtain ⟨kMem, kNeJ⟩ := selected_omit.mp hk
    let base := «omit» («omit» s j) k
    have sub : Included («omit» («omit» (adjoin s i) j) k) (adjoin base i) := by
      intro x hx
      have h₁ := selected_omit.mp hx
      have h₂ := selected_omit.mp h₁.1
      rcases selected_adjoin.mp h₂.1 with hxs | rfl
      · exact selected_adjoin.mpr (.inl (selected_omit.mpr
          ⟨selected_omit.mpr ⟨hxs, h₂.2⟩, h₁.2⟩))
      · exact selected_adjoin.mpr (.inr rfl)
    rcases selected_adjoin.mp kMem with kS | rfl
    · have drop : Included (adjoin base k) («omit» s j) := by
        intro x hx
        rcases selected_adjoin.mp hx with hx | rfl
        · exact (selected_omit.mp hx).1
        · exact selected_omit.mpr ⟨kS, kNeJ⟩
      have notSpan : ¬ cl.spans base k := fun h =>
        ind k kS (cl.mono (fun _ hx =>
          selected_omit.mpr ⟨(selected_omit.mp (selected_omit.mp hx).1).1,
            (selected_omit.mp hx).2⟩) h)
      exact essential j hjs (cl.mono drop (cl.exchange notSpan (cl.mono sub dep)))
    · apply essential j hjs
      apply cl.mono _ dep
      intro x hx
      obtain ⟨hx, ni⟩ := selected_omit.mp hx
      obtain ⟨hx, nj⟩ := selected_omit.mp hx
      exact selected_omit.mpr ⟨(selected_adjoin.mp hx).resolve_right ni, nj⟩

private theorem count_mono (xs : List (Fin n)) {s t : Mask n} (sub : Included s t) :
    xs.countP s ≤ xs.countP t := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    cases h₁ : s j <;> cases h₂ : t j
    · simpa [List.countP_cons, h₁, h₂] using ih
    · simp [List.countP_cons, h₁, h₂] <;> omega
    · have contradiction : t j = true := sub j h₁
      simp [h₂] at contradiction
    · simp only [List.countP_cons, h₁, h₂]
      omega

private theorem count_omit_lt (s : Mask n) {i : Fin n} (hi : Selected s i)
    (xs : List (Fin n)) (mem : i ∈ xs) : xs.countP («omit» s i) < xs.countP s := by
  induction xs with
  | nil => simp at mem
  | cons j js ih =>
    by_cases eq : j = i
    · subst j
      have htail := count_mono js (included_omit s i)
      have h₀ : «omit» s i i = false := by simp [«omit»]
      have h₁ : s i = true := hi
      simp [List.countP_cons, h₀, h₁] <;> omega
    · have htail := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      have same : «omit» s i j = s j := by simp [«omit», eq]
      cases h : s j <;> simp only [List.countP_cons, same, h] <;> omega

theorem list_minimum {α : Type} (xs : List α) (P : α → Prop) (cost : α → Nat)
    (nonempty : ∃ a ∈ xs, P a) :
    ∃ a ∈ xs, P a ∧ ∀ z ∈ xs, P z → cost a ≤ cost z := by
  classical
  induction xs with
  | nil => simpa using nonempty
  | cons x xs ih =>
    by_cases hx : P x
    · by_cases rest : ∃ a ∈ xs, P a
      · obtain ⟨y, hy, hPy, hmin⟩ := ih rest
        by_cases compare : cost x ≤ cost y
        · refine ⟨x, List.mem_cons_self, hx, ?_⟩
          intro z hz hPz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Nat.le_refl _
          · exact Nat.le_trans compare (hmin z hz hPz)
        · refine ⟨y, List.mem_cons_of_mem _ hy, hPy, ?_⟩
          intro z hz hPz
          rcases List.mem_cons.mp hz with rfl | hz
          · omega
          · exact hmin z hz hPz
      · refine ⟨x, List.mem_cons_self, hx, ?_⟩
        intro z hz hPz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Nat.le_refl _
        · exact False.elim (rest ⟨z, hz, hPz⟩)
    · obtain ⟨z, hz, hPz⟩ := nonempty
      have hz' := (List.mem_cons.mp hz).resolve_left (fun e => hx (e ▸ hPz))
      obtain ⟨y, hy, hPy, hmin⟩ := ih ⟨z, hz', hPz⟩
      refine ⟨y, List.mem_cons_of_mem _ hy, hPy, ?_⟩
      intro a ha hPa
      rcases List.mem_cons.mp ha with rfl | ha
      · exact False.elim (hx hPa)
      · exact hmin a ha hPa

/-- The fixed-point criterion in the rank expansion: the greatest-label
rule applies exactly on masks containing a broken circuit. -/
theorem eligible_iff_contains_broken (s : Mask n) :
    (∃ i, cl.spans (above s i) i) ↔ ContainsBrokenCircuit cl s := by
  constructor
  · rintro ⟨i, hi⟩
    let labels := (finEnum n).items
    let pool := (masks n).items
    let good (t : Mask n) := Included t (above s i) ∧ cl.spans t i
    obtain ⟨t, _, ⟨sub, span⟩, minimal⟩ :=
      list_minimum pool good (fun t => labels.countP t)
        ⟨above s i, (masks n).full _, (fun _ h => h), hi⟩
    have ni : ¬ Selected t i := fun h => by
      have h' := sub i h
      simp [Selected, above] at h'
    have essential : ∀ j, Selected t j → ¬ cl.spans («omit» t j) i := by
      intro j hj dep
      have good' : good («omit» t j) := ⟨fun x hx => sub x (included_omit t j x hx), dep⟩
      have hle := minimal («omit» t j) ((masks n).full _) good'
      exact (Nat.not_le_of_gt (count_omit_lt t hj labels ((finEnum n).full j))) hle
    exact ⟨adjoin t i, i, circuit_of_minimal_support cl ni span essential,
      selected_adjoin.mpr (.inr rfl), by simpa only [omit_adjoin t i ni] using sub⟩
  · rintro ⟨c, i, hc, hi, sub⟩
    exact ⟨i, cl.mono sub (circuit_spans_omitted cl hc hi)⟩

/-- Every dependent mask contains a circuit: minimize the support of
a dependence on one of its selected labels. -/
theorem exists_circuit_of_dependent {s : Mask n} (dependent : ¬ Independent cl s) :
    ∃ c, Circuit cl c ∧ Included c s := by
  classical
  obtain ⟨i, hi, span⟩ : ∃ i, Selected s i ∧ cl.spans («omit» s i) i := by
    apply Classical.byContradiction
    intro h
    exact dependent (fun i hi span => h ⟨i, hi, span⟩)
  let labels := (finEnum n).items
  let pool := (masks n).items
  let good (t : Mask n) := Included t («omit» s i) ∧ cl.spans t i
  obtain ⟨t, _, ⟨sub, dep⟩, minimal⟩ :=
    list_minimum pool good (fun t => labels.countP t)
      ⟨«omit» s i, (masks n).full _, (fun _ h => h), span⟩
  have ni : ¬ Selected t i := fun h => (selected_omit.mp (sub i h)).2 rfl
  have essential : ∀ j, Selected t j → ¬ cl.spans («omit» t j) i := by
    intro j hj dep'
    have good' : good («omit» t j) := ⟨fun x hx => sub x (included_omit t j x hx), dep'⟩
    have hle := minimal («omit» t j) ((masks n).full _) good'
    exact (Nat.not_le_of_gt (count_omit_lt t hj labels ((finEnum n).full j))) hle
  refine ⟨adjoin t i, circuit_of_minimal_support cl ni dep essential, ?_⟩
  intro j hj
  rcases selected_adjoin.mp hj with ht | rfl
  · exact (selected_omit.mp (sub _ ht)).1
  · exact hi

/-- The no-broken-circuit family consists of independent masks. -/
theorem nbc_independent {s : Mask n} (nbc : ¬ ContainsBrokenCircuit cl s) :
    Independent cl s := by
  classical
  apply Classical.byContradiction
  intro dep
  obtain ⟨c, hc, sub⟩ := exists_circuit_of_dependent cl dep
  obtain ⟨j, hj⟩ : ∃ j, Selected c j := by
    apply Classical.byContradiction
    intro h
    exact hc.1 (fun j hj => False.elim (h ⟨j, hj⟩))
  obtain ⟨i, _, hi, least⟩ := list_minimum (finEnum n).items (Selected c) Fin.val
    ⟨j, (finEnum n).full _, hj⟩
  apply nbc
  refine ⟨c, i, hc, hi, ?_⟩
  intro j hj
  obtain ⟨chosen, ne⟩ := selected_omit.mp hj
  have le := least j ((finEnum n).full j) chosen
  have lt : i < j := by omega
  simpa [Selected, above, lt] using (sub j chosen : Selected s j)

theorem rational_span_cut (b : Fin n → Vector d) {s : Mask n} {i j : Fin n}
    (hi : Span b s (b i)) (hj : Span b (adjoin s i) (b j)) : Span b s (b j) := by
  refine span_substitute (fun k hk => ?_) hj
  rcases selected_adjoin.mp hk with old | rfl
  · exact .column k old
  · exact hi

/-- The only additional span-law input needed to instantiate the circuit
tools for these rational columns is the ordinary span-exchange rule. -/
def rationalSpanRules (b : Fin n → Vector d)
    (exchange : ∀ {s : Mask n} {i j : Fin n}, ¬ Span b s (b i) →
      Span b (adjoin s j) (b i) → Span b (adjoin s i) (b j)) : SpanRules n where
  spans s i := Span b s (b i)
  mono sub h := span_substitute (fun i hi => .column i (sub i hi)) h
  cut := rational_span_cut b
  exchange := exchange

theorem cancel_fixed_iff_nbc (b : Fin n → Vector d) (s : Mask n)
    (exchange : ∀ {t : Mask n} {i j : Fin n}, ¬ Span b t (b i) →
      Span b (adjoin t j) (b i) → Span b (adjoin t i) (b j)) :
    cancel b s = s ↔ ¬ ContainsBrokenCircuit (rationalSpanRules b exchange) s := by
  rw [cancel_fixed_iff]
  constructor
  · intro no h
    obtain ⟨i, hi⟩ := (eligible_iff_contains_broken (rationalSpanRules b exchange) s).mpr h
    exact no i hi
  · intro no i hi
    exact no ((eligible_iff_contains_broken (rationalSpanRules b exchange) s).mp ⟨i, hi⟩)

end Papers.BrokenCircuit
