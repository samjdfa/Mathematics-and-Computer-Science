import OrientationPapers.DeterminantColumns
import OrientationPapers.NBCExpansion
import OrientationPapers.GenericFanPoints

namespace Papers.FaceQuotientBoundary

open Papers.ExteriorBoundary Papers.OrientedMinors

variable {E I : Type} [DecidableEq I]

private theorem duplicate_word {X : Type} (xs : List X) (dup : ¬ xs.Nodup) :
    ∃ p a q s, xs=p++a::q++a::s := by
  classical
  induction xs with
  | nil => exact False.elim (dup List.nodup_nil)
  | cons a xs ih =>
    by_cases h : a∈xs
    · obtain ⟨p,s,eq⟩ := List.append_of_mem h
      exact ⟨[],a,p,s,by simp [eq]⟩
    · obtain ⟨p,b,q,s,eq⟩ := ih (fun nd => dup (List.nodup_cons.mpr ⟨h,nd⟩))
      exact ⟨a::p,b,q,s,by simp [eq]⟩

private theorem move_to_front {X : Type} (x : X) (p s : List X) :
    (p++x::s).Perm (x::(p++s)) := by
  induction p with
  | nil => rfl
  | cons y p ih =>
    exact (.cons y ih).trans (.swap x y (p++s))

theorem alternating_zero_duplicate {X : Type} (f : List X → Int)
    (swap : ∀ p a b s, f (p++a::b::s)+f (p++b::a::s)=0)
    (repeat : ∀ p a s, f (p++a::a::s)=0) (w : List X) (dup : ¬ w.Nodup) :
    f w=0 := by
  obtain ⟨p,a,q,s,rfl⟩ := duplicate_word w dup
  have pm : (p++a::q++a::s).Perm (p++a::a::(q++s)) :=
    (move_to_front a q s).cons a |>.append_left p
  let circuit : List X → Prop := fun _ => False
  have respects : Descends circuit f := ⟨swap,repeat,fun _ _ _ h => h.elim⟩
  obtain ⟨σ,_,h⟩ := permutations_oriented (circuit := circuit) pm
  have eq := h f respects [] []
  simp only [List.nil_append,List.append_nil,repeat,Int.mul_zero] at eq
  exact eq

private theorem boundary_map {X Y : Type} (g : X → Y) (w : List X) (f : List Y → Int) :
    boundary (w.map g) f=boundary w (fun s => f (s.map g)) := by
  induction w generalizing f with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,boundary,ih]

def flagValue (layer : E → Option I) (order : List I) (w : List E) : Int :=
  determinant (order.map fun i z => if z=some i then 1 else 0) (w.map layer)

/-- The exterior flag evaluation kills a circuit when two
members lie in one flag layer, including two members outside
the full flag span (the layer none). -/
theorem descends_flagValue (circuit : List E → Prop) (layer : E → Option I) (order : List I)
    (collision : ∀ B, circuit B → ¬ (B.map layer).Nodup) :
    Descends circuit (flagValue layer order) := by
  let D := determinant (order.map fun i (z : Option I) => if z=some i then (1 : Int) else 0)
  have alt := determinant_alternating (order.map fun i (z : Option I) => if z=some i then (1 : Int) else 0)
  constructor
  · intro p a b s
    simpa [flagValue,List.map_append] using alt.1 (p.map layer) (layer a) (layer b) (s.map layer)
  · intro p a s
    simpa [flagValue,List.map_append] using alt.2 (p.map layer) (layer a) (s.map layer)
  · intro p B s hB
    let g (w : List (Option I)) := D (p.map layer++w++s.map layer)
    have dsc : Descends (fun _ => False) g := by
      refine ⟨?_ ,?_ ,fun _ _ _ h => h.elim⟩
      · intro q a b r
        simpa [g,List.append_assoc] using alt.1 (p.map layer++q) a b (r++s.map layer)
      · intro q a r
        simpa [g,List.append_assoc] using alt.2 (p.map layer++q) a (r++s.map layer)
    have ∂g := descends_boundary _ g dsc
    have vanish := alternating_zero_duplicate (fun w => boundary w g) ∂g.swap ∂g.repeated
      (B.map layer) (collision B hB)
    rw [boundary_map] at vanish
    simpa [g,D,flagValue,List.map_append] using vanish

theorem flagValue_diagonal (layer : E → Option I) (w : List E) (order : List I)
    (nd : order.Nodup) (aligned : w.map layer=order.map some) :
    flagValue layer order w=1 := by
  unfold flagValue
  rw [aligned]
  have p : (order.map some).Nodup := Papers.Graph.nodup_map (fun a b h => Option.some.inj h) _ nd
  simpa [List.map_map,eq_comm,Function.comp_def] using determinant_diagonal (order.map some) p

theorem flagValue_zero_if_outside (layer : E → Option I) (order : List I) (w : List E)
    (outside : none ∈ w.map layer) : flagValue layer order w=0 := by
  obtain ⟨p,q,eq⟩ := List.append_of_mem outside
  unfold flagValue
  rw [eq]
  apply determinant_zero_column
  rintro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  simp

theorem flagValue_zero_if_duplicate (layer : E → Option I) (order : List I) (w : List E)
    (duplicate : ¬ (w.map layer).Nodup) : flagValue layer order w=0 := by
  unfold flagValue
  have alt := determinant_alternating (order.map fun i (z : Option I) => if z=some i then (1 : Int) else 0)
  exact alternating_zero_duplicate _ alt.1 alt.2 _ duplicate

/-- A linear relation among words with diagonal flag tests has
zero coefficients. This is the independence step after the flags
of the independent NBC words have been chosen. -/
theorem independence_from_flags [DecidableEq E]
    (circuit : List E → Prop) (W : List (List E)) (nd : W.Nodup)
    (flag : ∀ w∈W, ∃ layer : E → Option I, ∃ order : List I,
      (∀ B, circuit B → ¬ (B.map layer).Nodup) ∧
      order.Nodup ∧ w.map layer=order.map some ∧
      ∀ u∈W, u≠w → none∈u.map layer ∨ ¬ (u.map layer).Nodup)
    (c : List E → Int) (rel : SameClass circuit (W.map fun w => (c w,w)) [])
    (w : List E) (hw : w∈W) : c w=0 := by
  obtain ⟨layer,order,circ,orderND,self,other⟩ := flag w hw
  let F := flagValue layer order
  have d := descends_flagValue circuit layer order circ
  have h := rel F d
  have eq : F w=1 := flagValue_diagonal layer w order orderND self
  have evaluateOnly (u : List E) (hu : u∈W) : c u*F u=RadonSupport.delta w 1 u*c u := by
    by_cases same : u=w
    · subst u; simp [eq,RadonSupport.delta]
    · have z : F u=0 := (other u hu same).elim
        (flagValue_zero_if_outside layer order u) (flagValue_zero_if_duplicate layer order u)
      simp [z,RadonSupport.delta,same]
  have hx : evaluate (W.map fun w => (c w,w)) F = c w := by
    simp only [evaluate,List.map_map,Function.comp_def]
    rw [List.map_congr_left evaluateOnly]
    exact RadonSupport.evaluation_single W nd (fun u (_ : Nat) => c u) w hw 1 0 |>.trans
      (Int.one_mul _)
  rw [hx] at h
  exact h

end Papers.FaceQuotientBoundary
