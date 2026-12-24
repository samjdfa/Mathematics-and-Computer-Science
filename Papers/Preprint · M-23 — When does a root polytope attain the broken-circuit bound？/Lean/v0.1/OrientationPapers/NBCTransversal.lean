import OrientationPapers.SpanFlag

namespace Papers.BrokenCircuit

variable {n : ℕ} (cl : SpanRules n)

private theorem tail_nbc {a : Fin n} {w : List (Fin n)} (h : nbcWord cl (a::w)) :
    nbcWord cl w := by
  have no : ¬ ContainsBrokenCircuit cl (supportOf w) := by
    rintro ⟨c,i,circ,hi,sub⟩
    apply h.2
    refine ⟨c,i,circ,hi,?_⟩
    intro j hj
    have ij := sub j hj
    simp only [Selected,above,Bool.and_eq_true,decide_eq_true_eq] at ij ⊢
    exact ⟨(supportOf_selected _ _).mpr (List.mem_cons_of_mem _
      ((supportOf_selected _ _).mp ij.1)),ij.2⟩
  exact ⟨nbc_independent cl no,no⟩

private theorem tail_component (a : Fin n) (w : List (Fin n)) :
    Included (supportOf w) (supportOf (a::w)) :=
  fun i hi => (supportOf_selected _ _).mpr (List.mem_cons_of_mem _ ((supportOf_selected _ _).mp hi))

variable (self : ∀ s i, Selected s i → cl.spans s i)
variable (empty : ∀ i, ¬cl.spans (supportOf []) i)

private theorem first_layer (a : Fin n) (w : List (Fin n)) (unique : (a::w).Nodup)
    (ind : Independent cl (supportOf (a::w))) :
    flagLayer cl empty (a::w) a=some 0 := by
  classical
  have h : ¬ cl.spans (supportOf w) a := by
    intro p
    apply ind a ((supportOf_selected _ _).mpr List.mem_cons_self)
    apply cl.mono _ p
    intro i hi
    have inside := (supportOf_selected _ _).mp hi
    exact selected_omit.mpr ⟨tail_component a w i hi,
      fun eq => (List.nodup_cons.mp unique).1 (eq ▸ inside)⟩
  have none := (flagLayer_none_iff cl empty w a).mpr h
  have whole := self (supportOf (a::w)) a ((supportOf_selected _ _).mpr List.mem_cons_self)
  simp [flagLayer,none,whole]

private theorem remove_first_spans (a : Fin n) (U V : List (Fin n))
    (Va : ¬cl.spans (supportOf V) a)
    (inV : ∀ i ∈ U, cl.spans (supportOf V) i)
    (equal : SameSpan cl (supportOf (a::U)) (supportOf (a::V))) :
    SameSpan cl (supportOf U) (supportOf V) := by
  intro i
  constructor
  · intro hs
    exact span_substitute_labels cl (fun j hj => inV j ((supportOf_selected _ _).mp hj)) hs
  · intro hs
    by_contra no
    have lifted := (equal i).mpr (cl.mono (tail_component a V) hs)
    rw [support_cons] at lifted
    have other := cl.exchange no lifted
    apply Va
    apply span_substitute_labels cl _ other
    intro j hj
    rcases selected_adjoin.mp hj with now | rfl
    · exact inV j ((supportOf_selected _ _).mp now)
    · exact hs

/-- Two increasing NBC words in the same span cannot give distinct
nonzero evaluations against the tail flag of one of them. -/
theorem nbc_flag_unique (u v : List (Fin n))
    (un : u.Nodup) (vn : v.Nodup) (uo : u.Pairwise (·<·)) (vo : v.Pairwise (·<·))
    (ub : nbcWord cl u) (vb : nbcWord cl v) (span : SameSpan cl (supportOf u) (supportOf v))
    (off : none∉u.map (flagLayer cl empty v)) (nodes : (u.map (flagLayer cl empty v)).Nodup) :
    u=v := by
  classical
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | cons a u =>
      have at := self (supportOf (a::u)) a ((supportOf_selected _ _).mpr List.mem_cons_self)
      exact False.elim (empty a ((span a).mp at))
  | cons b v ih =>
    cases u with
    | nil =>
      have at := self (supportOf (b::v)) b ((supportOf_selected _ _).mpr List.mem_cons_self)
      exact False.elim (empty b ((span b).mpr at))
    | cons a u =>
      have aSpans := self (supportOf (a::u)) a ((supportOf_selected _ _).mpr List.mem_cons_self)
      have bSpans := self (supportOf (b::v)) b ((supportOf_selected _ _).mpr List.mem_cons_self)
      have ab := nbc_flat_least cl uo ub ((span b).mpr bSpans)
      have ba := nbc_flat_least cl vo vb ((span a).mp aSpans)
      have eq : a=b := le_antisymm ab ba
      subst a
      have layerB := first_layer cl self empty b v vn vb.1
      have separate : some 0 ∉ u.map (flagLayer cl empty (b::v)) := by
        have h := (List.nodup_cons.mp nodes).1
        simpa [layerB] using h
      have tails (i : Fin n) (hi : i∈u) : cl.spans (supportOf v) i := by
        by_contra h
        have none := (flagLayer_none_iff cl empty v i).mpr h
        have src := self (supportOf (b::u)) i
          ((supportOf_selected _ _).mpr (List.mem_cons_of_mem _ hi))
        have dst := (span i).mp src
        have code : flagLayer cl empty (b::v) i=some 0 := by simp [flagLayer,none,dst]
        exact separate (List.mem_map.mpr ⟨i,hi,code⟩)
      have noB : ¬ cl.spans (supportOf v) b := by
        intro hs
        apply vb.1 b ((supportOf_selected _ _).mpr List.mem_cons_self)
        apply cl.mono _ hs
        intro i hi
        have hi' := (supportOf_selected _ _).mp hi
        exact selected_omit.mpr ⟨tail_component b v i hi,
          fun eq => (List.nodup_cons.mp vn).1 (eq ▸ hi')⟩
      have spanTail := remove_first_spans cl b u v noB tails span
      have tailOff : none∉u.map (flagLayer cl empty v) := by
        rintro h
        obtain ⟨i,hi,none⟩ := List.mem_map.mp h
        exact (flagLayer_none_iff cl empty v i).mp none (tails i hi)
      have mapTail :
          u.map (flagLayer cl empty (b::v)) =
            (u.map (flagLayer cl empty v)).map (Option.map Nat.succ) := by
        simp only [List.map_map,Function.comp_def]
        apply List.map_congr_left
        intro i hi
        cases h : flagLayer cl empty v i with
        | none => exact False.elim ((flagLayer_none_iff cl empty v i).mp h (tails i hi))
        | some k => simp [flagLayer,h]
      have tailND := (List.nodup_cons.mp nodes).2
      rw [mapTail] at tailND
      have nd : (u.map (flagLayer cl empty v)).Nodup := tailND.of_map
      exact congrArg (List.cons b) (ih u (List.nodup_cons.mp un).2 (List.nodup_cons.mp vn).2
        (List.pairwise_cons.mp uo).2 (List.pairwise_cons.mp vo).2
        (tail_nbc cl ub) (tail_nbc cl vb) spanTail tailOff nd)

/-- An independent ordered word meets the layers of its tail flag
in their original order. -/
theorem nbc_flag_diagonal (w : List (Fin n)) (nd : w.Nodup) (h : nbcWord cl w) :
    w.map (flagLayer cl empty w)=(List.range w.length).map some := by
  classical
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have h' := tail_nbc cl h
    have sub : w.map (flagLayer cl empty (a::w)) =
        (w.map (flagLayer cl empty w)).map (Option.map Nat.succ) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      cases e : flagLayer cl empty w i with
      | none =>
        exact False.elim ((flagLayer_none_iff cl empty w i).mp e
          (self _ _ ((supportOf_selected _ _).mpr hi)))
      | some _ => simp [flagLayer,e,Function.comp_def]
    simp only [List.map_cons,first_layer cl self empty a w (List.nodup_cons.mpr ⟨out,nd⟩) h.1,
      sub,ih nd h',List.length_cons,List.range_succ_eq_map,List.map_map,Function.comp_def,Option.map_some]

open FaceQuotientBoundary

theorem nbc_span_independence (W : List (List (Fin n))) (unique : W.Nodup)
    (span : ∀ u∈W, ∀ v∈W, SameSpan cl (supportOf u) (supportOf v))
    (basis : ∀ w∈W, w.Nodup ∧ w.Pairwise (·<·) ∧ nbcWord cl w)
    (c : List (Fin n) → Int)
    (relation : SameClass (circuitWord cl) (W.map fun w => (c w,w)) []) :
    ∀ w∈W, c w=0 := by
  apply independence_from_flags (I := ℕ) _ W unique _ c relation
  intro w hw
  obtain ⟨nd,ord,b⟩ := basis w hw
  refine ⟨flagLayer cl empty w,List.range w.length,flagLayer_circuit_collision cl empty w,
    List.nodup_range,nbc_flag_diagonal cl self empty w nd b,?_⟩
  intro v hv ne
  obtain ⟨vnd,vo,vb⟩ := basis v hv
  by_cases outside : none∈v.map (flagLayer cl empty w)
  · exact Or.inl outside
  · exact Or.inr (fun distinct => ne (nbc_flag_unique cl self empty v w vnd nd vo ord
      vb b (span v hv w hw) outside distinct))

end Papers.BrokenCircuit
