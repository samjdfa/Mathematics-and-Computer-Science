import OrientationPapers.FanExpansionMap

namespace Papers.BrokenCircuit

open FaceQuotientBoundary

variable {n : Nat} (cl : SpanRules n)

def ProperFaceSpan (v w : List (Fin n)) : Prop :=
  (∀ i, cl.spans (supportOf v) i → cl.spans (supportOf w) i) ∧
  ∃ i, cl.spans (supportOf w) i ∧ ¬ cl.spans (supportOf v) i

private theorem properFaceSpan_trans {u v w : List (Fin n)}
    (a : ProperFaceSpan cl u v) (b : ProperFaceSpan cl v w) : ProperFaceSpan cl u w := by
  obtain ⟨i,hi,hn⟩ := b.2
  exact ⟨fun j uJ => b.1 j (a.1 j uJ),i,hi,fun uI => hn (a.1 i uI)⟩

private theorem properFaceSpan_irrefl (w : List (Fin n)) : ¬ ProperFaceSpan cl w w :=
  fun h => by obtain ⟨i,yes,no⟩ := h.2; exact no yes

private theorem choose_minimal_word (W : List (List (Fin n))) (existsWord : W≠[]) :
    ∃ w∈W, ∀ v∈W, ¬ ProperFaceSpan cl v w := by
  classical
  induction W with
  | nil => exact False.elim (existsWord rfl)
  | cons a W ih =>
    by_cases h : W=[]
    · subst W
      refine ⟨a,List.mem_cons_self,?_⟩
      intro v hv
      have eq : v=a := by simpa using hv
      simpa [eq] using properFaceSpan_irrefl cl a
    · obtain ⟨w,hw,small⟩ := ih h
      by_cases first : ProperFaceSpan cl a w
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | tail
        · exact properFaceSpan_irrefl cl a
        · exact fun h => small v tail (properFaceSpan_trans cl h first)
      · refine ⟨w,List.mem_cons_of_mem _ hw,?_⟩
        intro v hv
        exact (List.mem_cons.mp hv).elim (fun eq => eq.symm ▸ first) (small v)

variable (self : ∀ s i, Selected s i → cl.spans s i)
variable (empty : ∀ i, ¬cl.spans (supportOf []) i)

/-- Flag independence globally, with no common-span hypothesis.
Take the flag at a minimal span with nonzero coefficient. It kills
all terms outside that span and all the other NBC words in it. -/
theorem nbc_independence_all_spans (W : List (List (Fin n))) (unique : W.Nodup)
    (basis : ∀ w∈W, w.Nodup ∧ w.Pairwise (·<·) ∧ nbcWord cl w)
    (c : List (Fin n) → Int)
    (relation : SameClass (circuitWord cl) (W.map fun w => (c w,w)) []) :
    ∀ w∈W, c w=0 := by
  classical
  intro v hv
  by_contra nonzero
  let active := W.filter fun w => decide (c w≠0)
  have activeV : v∈active := List.mem_filter.mpr ⟨hv,by simp [nonzero]⟩
  obtain ⟨w,hit,minimal⟩ := choose_minimal_word cl active (by intro h; simp [h] at activeV)
  have hw := (List.mem_filter.mp hit).1
  have cw : c w≠0 := by simpa using (List.mem_filter.mp hit).2
  obtain ⟨wnd,wo,wb⟩ := basis w hw
  let layer := flagLayer cl empty w
  let order := List.range w.length
  let F := flagValue layer order
  have d : Descends (circuitWord cl) F :=
    descends_flagValue _ _ _ (flagLayer_circuit_collision cl empty w)
  have diagonal : F w=1 := flagValue_diagonal _ _ _ List.nodup_range
    (nbc_flag_diagonal cl self empty w wnd wb)
  have individual (u : List (Fin n)) (hu : u∈W) :
      c u*F u=RadonSupport.delta w 1 u*c u := by
    by_cases eq : u=w
    · subst u; simp [diagonal,RadonSupport.delta]
    · by_cases cu : c u=0
      · simp [cu]
      · have ua : u∈active := List.mem_filter.mpr ⟨hu,by simp [cu]⟩
        have f0 : F u=0 := by
          by_cases outside : none∈u.map layer
          · exact flagValue_zero_if_outside layer order u outside
          · by_cases duplicate : ¬ (u.map layer).Nodup
            · exact flagValue_zero_if_duplicate layer order u duplicate
            · have contains (i : Fin n) (hi : Selected (supportOf u) i) : cl.spans (supportOf w) i := by
                by_contra hn
                have eq := (flagLayer_none_iff cl empty w i).mpr hn
                exact outside (List.mem_map.mpr ⟨i,(supportOf_selected _ _).mp hi,eq⟩)
              have subset (i : Fin n) : cl.spans (supportOf u) i → cl.spans (supportOf w) i :=
                span_substitute_labels cl contains
              have same : SameSpan cl (supportOf u) (supportOf w) := by
                intro i
                constructor
                · exact subset i
                · intro hi
                  by_contra hn
                  exact minimal u ua ⟨subset,i,hi,hn⟩
              obtain ⟨und,uo,ub⟩ := basis u hu
              exact False.elim (eq (nbc_flag_unique cl self empty u w und wnd uo wo ub wb same
                outside (Classical.not_not.mp duplicate)))
        simp [f0,RadonSupport.delta,eq]
  have h := relation F d
  simp only [evaluate,List.map_map,Function.comp_def,List.map_nil,List.sum_nil] at h
  rw [List.map_congr_left individual] at h
  change RadonSupport.evaluation W (fun u (_ : Nat) => c u) (RadonSupport.delta w 1) 0=0 at h
  rw [RadonSupport.evaluation_single W unique _ w hw,Int.one_mul] at h
  exact cw h

/-- Coordinates are unique for arbitrary sums of NBC words, even
when the deletion map has mixed their spans. -/
theorem all_nbc_coordinates_unique (W : List (List (Fin n))) (nd : W.Nodup)
    (basis : ∀ w∈W, w.Nodup ∧ w.Pairwise (·<·) ∧ nbcWord cl w)
    (U V : WordSum (Fin n)) (coverU : ∀ t∈U, t.2∈W) (coverV : ∀ t∈V, t.2∈W)
    (equal : SameClass (circuitWord cl) U V) (w : List (Fin n)) (hw : w∈W) :
    coefficient U w=coefficient V w := by
  let c (x : List (Fin n)) := coefficient U x-coefficient V x
  have rel : SameClass (circuitWord cl) (W.map fun x => (c x,x)) [] := by
    intro f hf
    have eq := equal f hf
    rw [evaluate_coordinates U W nd coverU f,evaluate_coordinates V W nd coverV f] at eq
    have difference (L : List (List (Fin n))) (g h : List (Fin n) → Int) :
        (L.map fun a => g a-h a).sum = (L.map g).sum-(L.map h).sum := by
      induction L with
      | nil => rfl
      | cons a L ih => simp only [List.map_cons,List.sum_cons,ih]; omega
    simp only [evaluate,List.map_map,Function.comp_def,List.map_nil,List.sum_nil,c,Int.sub_mul,difference]
    omega
  exact Int.sub_eq_zero.mp (nbc_independence_all_spans cl self empty W nd basis c rel w hw)

end Papers.BrokenCircuit

namespace Papers.FaceQuotientBoundary

variable {E : Type}

def expandSum (expansion : List E → WordSum E) (T : WordSum E) : WordSum E :=
  T.flatMap fun t => (expansion t.2).map fun w => (t.1*w.1,w.2)

private theorem evaluate_scaled (a : Int) (T : WordSum E) (f : List E → Int) :
    evaluate (T.map fun t => (a*t.1,t.2)) f=a*evaluate T f := by
  induction T with
  | nil => simp [evaluate]
  | cons w T ih =>
    simp only [evaluate,List.map_cons,List.sum_cons] at ih ⊢
    rw [← Int.mul_assoc,ih,Int.mul_add]

theorem expansion_preserves_class (circuit : List E → Prop) (T : WordSum E)
    (expansion : List E → WordSum E)
    (valid : ∀ t∈T, SameClass circuit [(1,t.2)] (expansion t.2)) :
    SameClass circuit T (expandSum expansion T) := by
  intro f hf
  induction T with
  | nil => rfl
  | cons a T ih =>
    have step := valid a List.mem_cons_self f hf
    have rest := ih (fun t ht => valid t (List.mem_cons_of_mem _ ht))
    have adj : f a.2=evaluate (expansion a.2) f := by simpa [evaluate] using step
    change evaluate (a::T) f=evaluate
      (((expansion a.2).map fun w => (a.1*w.1,w.2))++expandSum expansion T) f
    rw [show ∀ U V : WordSum E, evaluate (U++V) f=evaluate U f+evaluate V f by
      intro U V; simp [evaluate,List.sum_append],evaluate_scaled,← adj,← rest]
    rfl

theorem expandSum_delete_same_class (circuit : List E → Prop) (T : WordSum E)
    (expansion : List E → WordSum E)
    (top : ∀ t∈T, SameClass circuit [(1,t.2)] (expansion t.2))
    (lower : ∀ t∈delete T, SameClass circuit [(1,t.2)] (expansion t.2)) :
    SameClass circuit (delete (expandSum expansion T)) (expandSum expansion (delete T)) := by
  intro f hf
  have h := delete_respects_circuits (expansion_preserves_class circuit T expansion top)
  exact (h f hf).symm.trans (expansion_preserves_class circuit (delete T) expansion lower f hf)

end Papers.FaceQuotientBoundary

namespace Papers.BrokenCircuit

open FaceQuotientBoundary

/-- On absolute chains, expanding after deletion and deleting
after expansion have exactly the same NBC coordinates. Tensor
coefficients can be evaluated at any exterior coordinate before
applying this identity. -/
theorem nbc_expansion_commutes (cl : SpanRules n)
    (self : ∀ s i, Selected s i → cl.spans s i)
    (empty : ∀ i, ¬cl.spans (supportOf []) i)
    (T : WordSum (Fin n)) (expansion : List (Fin n) → WordSum (Fin n))
    (top : ∀ t∈T, SameClass (circuitWord cl) [(1,t.2)] (expansion t.2))
    (lower : ∀ t∈delete T, SameClass (circuitWord cl) [(1,t.2)] (expansion t.2))
    (W : List (List (Fin n))) (nd : W.Nodup)
    (basis : ∀ w∈W, w.Nodup ∧ w.Pairwise (·<·) ∧ nbcWord cl w)
    (coversDelete : ∀ t∈delete (expandSum expansion T), t.2∈W)
    (coversExpand : ∀ t∈expandSum expansion (delete T), t.2∈W) (w : List (Fin n)) (hw : w∈W) :
    coefficient (delete (expandSum expansion T)) w =
      coefficient (expandSum expansion (delete T)) w :=
  all_nbc_coordinates_unique cl self empty W nd basis _ _ coversDelete coversExpand
    (expandSum_delete_same_class (circuitWord cl) T expansion top lower) w hw

end Papers.BrokenCircuit
