import Saf.ConditionalAverage

open scoped BigOperators

namespace Saf.Articulation

variable {X Y E F G Q : Type*}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [LinearOrder E] [Fintype F] [LinearOrder F] [LinearOrder (E ⊕ F)]
  [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

/-- With the root fixed in the left part, the right part is
conditioned on the left assignment's actual attachment spin. -/
noncomputable def terminalJoinEquiv (A : RightAction G Q) (x r : X) (y : Y)
    (D : GainDigraph X E G) (H : GainDigraph Y F G) (J : Finset E) (K : Finset F) (s : Q) :
    (conditionalSuccessful A (glue x y D H) (joinEdges J K) (.inl r) s : Type _) ≃
      (Σ u : (conditionalSuccessful A D J r s : Type _),
        (conditionalSuccessful A H K y (u.val x) : Type _)) := by
  let left (a : Join X Y y → Q) := a ∘ Sum.inl
  let right (a : Join X Y y → Q) := a ∘ rightIn x y
  let L := conditionalSuccessful A D J r s
  let R (u : L) := conditionalSuccessful A H K y (u.val x)
  let T := conditionalSuccessful A (glue x y D H) (joinEdges J K) (.inl r) s
  have hL (a : T) : left a.val∈L := by
    obtain ⟨hA,hR⟩ := (mem_conditional A (glue x y D H) (joinEdges J K) (.inl r) s _).mp a.property
    exact (mem_conditional A D J r s _).mpr
      ⟨fun e he => hA (.inl e) ((mem_join_left J K e).mpr he),hR⟩
  let project (a : T) : Σ u : L, (R u : Type _) :=
    ⟨⟨left a.val,hL a⟩,⟨right a.val,by
      obtain ⟨hA,_⟩ := (mem_conditional A (glue x y D H) (joinEdges J K) (.inl r) s _).mp a.property
      exact (mem_conditional A H K y (left a.val x) _).mpr
        ⟨fun e he => hA (.inr e) ((mem_join_right J K e).mpr he),by simp [left,right,rightIn_root]⟩⟩⟩
  let join (u : L) (v : R u) := joinFunction (y := y) u.val v.val
  have hRight (u : L) (v : R u) : right (join u v)=v.val :=
    funext (joinFunction_right u.val v.val
      ((mem_conditional A H K y (u.val x) _).mp v.property).2.symm)
  let embed (p : Σ u : L, (R u : Type _)) : T :=
    ⟨join p.1 p.2,by
      obtain ⟨hl,hs⟩ := (mem_conditional A D J r s _).mp p.1.property
      have hr := ((mem_conditional A H K y (p.1.val x) _).mp p.2.property).1
      apply (mem_conditional A (glue x y D H) (joinEdges J K) (.inl r) s _).mpr
      refine ⟨?_,hs⟩
      rintro (e|e) he
      · exact hl e ((mem_join_left J K e).mp he)
      · change A.act (right (join p.1 p.2) (H.tail e)) (H.gain e)≤
          right (join p.1 p.2) (H.head e)
        rw [hRight]
        exact hr e ((mem_join_right J K e).mp he)⟩
  refine ⟨project,embed,?_,?_⟩
  · intro a
    apply Subtype.ext
    apply joinFunction_ext (x := x)
    · intro v; rfl
    · exact congrFun (hRight (project a).1 (project a).2)
  · rintro ⟨a,b⟩
    refine Sigma.ext (Subtype.ext rfl) ?_
    exact heq_of_eq (Subtype.ext (hRight a b))

noncomputable def conditionalScale {V L : Type*} [Fintype V] [DecidableEq L]
    (D : GainDigraph V L G) (q z : ℝ) (J : Finset L) : ℝ :=
  let c := componentsCard D J-1
  (-1:ℝ)^(Fintype.card V-1+J.card)*z^c/q^c

noncomputable def terminalTerm {V L : Type*} [Fintype V] [Fintype L] [LinearOrder L]
    (A : RightAction G Q) (D : GainDigraph V L G) (r x : V) (s : Q) (z : ℝ) (J : Finset L)
    (f : Q → ℝ) : ℝ :=
  conditionalScale D (Fintype.card Q) z J*
    ∑ a∈conditionalSuccessful A D J r s, f (a x)

noncomputable def terminalValue {V L : Type*} [Fintype V] [Fintype L] [LinearOrder L]
    (useDijoins : Bool) (A : RightAction G Q) (D : GainDigraph V L G) (r x : V)
    (s : Q) (z : ℝ) (f : Q → ℝ) : ℝ :=
  ∑ J∈selections useDijoins D, terminalTerm A D r x s z J f

theorem conditionalTerm_eq_scale_count {V L : Type*} [Fintype V] [Fintype L] [LinearOrder L]
    (A : RightAction G Q) (D : GainDigraph V L G) (r : V) (s : Q) (z : ℝ) (J : Finset L) :
    conditionalTerm A D r s z J=conditionalScale D (Fintype.card Q) z J*
      ((conditionalSuccessful A D J r s).card:ℝ) := by
  unfold conditionalTerm conditionalScale
  dsimp only
  ring

theorem terminalTerm_one {V L : Type*} [Fintype V] [Fintype L] [LinearOrder L]
    (A : RightAction G Q) (D : GainDigraph V L G) (r x : V) (s : Q) (z : ℝ) (J : Finset L) :
    terminalTerm A D r x s z J (fun _ => 1)=conditionalTerm A D r s z J := by
  rw [conditionalTerm_eq_scale_count]
  simp [terminalTerm]

theorem conditionalScale_glue (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (J : Finset E) (K : Finset F) (q z : ℝ) :
    conditionalScale (glue x y D H) q z (joinEdges J K)=
      conditionalScale D q z J*conditionalScale H q z K := by
  have hDim : Fintype.card (Join X Y y)-1= (Fintype.card X-1)+(Fintype.card Y-1) := by
    simp only [Fintype.card_sum,card_erase_point]
    have hX : 0<Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  unfold conditionalScale
  dsimp only
  rw [hDim,joinEdges_card,joinEdges_components,
    show (Fintype.card X-1+(Fintype.card Y-1))+(J.card+K.card)=
      (Fintype.card X-1+J.card)+(Fintype.card Y-1+K.card) by omega]
  simp only [pow_add]
  ring

theorem conditionalTerm_glue_terminal (A : RightAction G Q) (r x : X) (y : Y)
    (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (J : Finset E) (K : Finset F) (s : Q) (z : ℝ) :
    conditionalTerm A (glue x y D H) (.inl r) s z (joinEdges J K)=
      terminalTerm A D r x s z J (fun q => conditionalTerm A H y q z K) := by
  classical
  have hc := Fintype.card_congr (terminalJoinEquiv A x r y D H J K s)
  rw [Fintype.card_sigma,Fintype.card_coe] at hc
  simp only [Fintype.card_coe] at hc
  rw [conditionalTerm_eq_scale_count,conditionalScale_glue,hc]
  push_cast
  unfold terminalTerm
  simp_rw [conditionalTerm_eq_scale_count]
  rw [← Finset.mul_sum,Finset.sum_attach,mul_assoc]

private theorem terminalTerm_sum {V L : Type*} [Fintype V] [Fintype L] [LinearOrder L]
    (A : RightAction G Q) (D : GainDigraph V L G) (r x : V) (s : Q) (z : ℝ)
    (J : Finset L) {I : Type*} (S : Finset I) (f : I → Q → ℝ) :
    terminalTerm A D r x s z J (fun q => ∑ i∈S, f i q)=
      ∑ i∈S, terminalTerm A D r x s z J (f i) := by
  unfold terminalTerm
  rw [Finset.sum_comm,Finset.mul_sum]

/-- Attach a graph at an arbitrary second terminal. The exact
conditional expression is obtained by applying the first graph's
transfer operator to the second graph's conditional value. -/
theorem conditionalValue_glue_terminal (useDijoins : Bool) (A : RightAction G Q)
    (r x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G) (s : Q) (z : ℝ) :
    conditionalValue useDijoins A (glue x y D H) (.inl r) s z=
      terminalValue useDijoins A D r x s z (fun q => conditionalValue useDijoins A H y q z) := by
  classical
  unfold conditionalValue terminalValue
  simp_rw [terminalTerm_sum]
  let e := selectionJoinEquiv useDijoins x y D H
  have he (p : (selections useDijoins D : Type _) × (selections useDijoins H : Type _)) :
      (e p).val=joinEdges p.1.val p.2.val := rfl
  rw [← Finset.sum_attach,
    ← Fintype.sum_equiv e (fun p => terminalTerm A D r x s z p.1.val
      (fun q => conditionalTerm A H y q z p.2.val)) _
      (fun p => by rw [he,conditionalTerm_glue_terminal]),
    Fintype.sum_prod_type]
  simp_rw [Finset.sum_attach]

end Saf.Articulation
