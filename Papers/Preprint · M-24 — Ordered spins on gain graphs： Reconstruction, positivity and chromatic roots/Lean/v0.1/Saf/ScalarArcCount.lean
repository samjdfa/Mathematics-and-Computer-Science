import Saf.ScalarFolding

open scoped BigOperators

namespace Saf.Scalar

variable {A V E G : Type*} [PartialOrder A] [Fintype A] [DecidableLE A]
  [Group G] [Fintype E] [Fintype V]
  (D : GainDigraph V E G) (A₀ : RightAction G A)
  {v : Anchors A → ℕ} (hv : ∀ a g, v (actedAnchors A₀ a g) = v a)

noncomputable def recordedArcs (f : V → Marked v) : Finset E := by
  classical
  exact Finset.univ.filter fun e =>
    upper (markedAct A₀ v hv (f (D.tail e)) (D.gain e)) < lower (f (D.head e))

noncomputable def codeWeight (w : Anchors A → ℕ) (f : V → Marked v) (e : E) : ℕ := by
  classical
  let l := upper (markedAct A₀ v hv (f (D.tail e)) (D.gain e))
  let r := lower (f (D.head e))
  exact if h : l < r then w ⟨(l,r),h⟩ else 0

/-- The low digit of the code is the number of recorded arcs. -/
theorem totalCode_count (w : Anchors A → ℕ) (R₀ : ℕ) (f : V → Marked v) :
    totalCode D A₀ hv (fun a => 1+R₀*w a) f =
      (recordedArcs D A₀ hv f).card + R₀*∑ e, codeWeight D A₀ hv w f e := by
  classical
  unfold totalCode
  rw [Finset.mul_sum,Finset.card_eq_sum_ones,recordedArcs,Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  let x := markedAct A₀ v hv (f (D.tail e)) (D.gain e)
  let y := f (D.head e)
  by_cases h : upper x < lower y
  · rw [intervalCode_of_lt _ h]
    simp [codeWeight,x,y] at h ⊢
    simp [h]
  · rw [intervalCode_of_not_lt _ h]
    simp [codeWeight,x,y] at h ⊢
    simp [h]

theorem totalCode_count_mod (w : Anchors A → ℕ) (R₀ : ℕ) (f : V → Marked v)
    (hR : Fintype.card E < R₀) :
    totalCode D A₀ hv (fun a => 1+R₀*w a) f % R₀ =
      (recordedArcs D A₀ hv f).card := by
  rw [totalCode_count,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  exact (Finset.card_le_univ _).trans_lt hR

/-- When all arcs are recorded by a base assignment, the total
interval error is zero, since all the endpoints are distinct. -/
theorem base_error_zero (f : V → A) (h : recordedArcs D A₀ hv (fun x => .inl (f x)) = Finset.univ) :
    totalError D A₀ hv (fun x => .inl (f x)) = 0 := by
  classical
  unfold totalError
  refine Finset.sum_eq_zero (fun e _ => ?_)
  have hm : e ∈ recordedArcs D A₀ hv (fun x => .inl (f x)) := h.symm ▸ Finset.mem_univ _
  have hlt : A₀.act (f (D.tail e)) (D.gain e) < f (D.head e) :=
    (Finset.mem_filter.mp hm).2
  have hmark : MarkedLE (v := v) (.inl (A₀.act (f (D.tail e)) (D.gain e)))
      (.inl (f (D.head e))) := Or.inr hlt.le
  change intervalError (v := v) (.inl (A₀.act (f (D.tail e)) (D.gain e)))
    (.inl (f (D.head e))) = 0
  simp [intervalError,hmark,hlt.ne,markerIndicator,upper,lower]

/-- The positive ordinary integer folds recover the maximum number
of recorded arcs. A single assignment recording every arc supplies
the attaining fold before reduction modulo p. -/
theorem folded_arc_maximum (w : Anchors A → ℕ) (R₀ : ℕ) (hR : Fintype.card E < R₀)
    (S : Finset (V → Marked v)) (f₀ : V → Marked v) (hf : f₀ ∈ S)
    (hall : recordedArcs D A₀ hv f₀ = Finset.univ) :
    let code := fun a => 1+R₀*w a
    let U := fun k => ∑ f ∈ S.filter (fun f => totalCode D A₀ hv code f = k),
      2^totalError D A₀ hv f
    (∀ k, 0 < U k → k%R₀ ≤ Fintype.card E) ∧
      ∃ k, 0 < U k ∧ k%R₀ = Fintype.card E := by
  classical
  dsimp only
  constructor
  · intro k hk
    obtain ⟨f,hmem⟩ : (S.filter (fun f => totalCode D A₀ hv (fun a => 1+R₀*w a) f = k)).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at hk
      omega
    rw [← (Finset.mem_filter.mp hmem).2,totalCode_count_mod _ _ _ _ _ hR]
    exact Finset.card_le_univ _
  · let k := totalCode D A₀ hv (fun a => 1+R₀*w a) f₀
    refine ⟨k,?_,?_⟩
    · have hm := Finset.mem_filter.mpr ⟨hf,show totalCode D A₀ hv (fun a => 1+R₀*w a) f₀ = k from rfl⟩
      have hterm := Finset.single_le_sum (f := fun f => (2:ℕ)^totalError D A₀ hv f)
        (fun _ _ => Nat.zero_le _) hm
      exact (by positivity : 0 < (2:ℕ)^totalError D A₀ hv f₀).trans_le hterm
    · dsimp [k]
      rw [totalCode_count_mod _ _ _ _ _ hR,hall,Finset.card_univ]

/-- The manuscript's topological-row assignment records all arcs,
independently of the gains. -/
theorem topological_rows_record_all {L : ℕ} [Fintype G]
    {v : Anchors (RowPoint L G) → ℕ}
    (hv : ∀ a g, v (actedAnchors (rowAction L) a g) = v a)
    (τ : V → Fin L) (hτ : ∀ e, τ (D.tail e) < τ (D.head e)) :
    recordedArcs D (rowAction L) hv (fun x => .inl ⟨τ x,1⟩) = Finset.univ := by
  classical
  letI : DecidableLE (RowPoint L G) := Classical.decRel _
  ext e
  simp only [recordedArcs,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  change (⟨τ (D.tail e),1*D.gain e⟩ : RowPoint L G) < ⟨τ (D.head e),1⟩
  exact (rowPoint_lt _ _).mpr (hτ e)

end Saf.Scalar
