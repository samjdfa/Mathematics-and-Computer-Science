import PmrLogGap.Handoff

namespace PmrLogGap.Subdivision

open Projection SiteGraph

variable {E V : Type*} {H : Source E V} {n : ℕ} (P : Ports H n)
    [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

structure ReductionNumbering extends CompleteNumbering P where
  relay_kind : ∀ e k, P.kind (.inr (e,k)) = 2

def uniform (a : Orientation E) : Link E n → Bool := fun j => a j.1

/-- Off the changing edge the orientation is constant. Reverse its
links starting at the old head, whichever end that is. -/
def frontier (a b : Orientation E) (e : E) (t : ℕ) (j : Link E n) : Bool :=
  if j.1 = e ∧ (if a e then n+3 ≤ j.2.val+t else j.2.val < t)
  then b j.1 else a j.1

private theorem frontier_zero (a b : Orientation E) (e : E) :
    frontier a b (n := n) e 0 = uniform a := by
  funext j
  have hk := j.2.isLt
  cases h : a e <;> simp [frontier,uniform,h] <;> omega

private theorem frontier_end (a b : Orientation E) (e : E) (h : ∀ f, f ≠ e → a f = b f) :
    frontier a b (n := n) e (n+3) = uniform b := by
  funext j
  have hk := j.2.isLt
  by_cases he : j.1 = e
  · cases h' : a e <;> simp [frontier,uniform,he,h'] <;> omega
  · simp [frontier,uniform,he,h]

/-- Adjacent frontiers reverse a single link. -/
private theorem frontier_step (a b : Orientation E) (e : E) (t : ℕ) (ht : t < n+3)
    (hne : a e ≠ b e) :
    ∃ j : Link E n, frontier a b e t j ≠ frontier a b e (t+1) j ∧
      ∀ i, i ≠ j → frontier a b e t i = frontier a b e (t+1) i := by
  by_cases ha : a e = true
  · let j : Link E n := (e,⟨n+2-t,by omega⟩)
    refine ⟨j,?_,?_⟩
    · simp [frontier, j, ha, show ¬ n+3 ≤ n+2-t+t by omega,
        show n+3 ≤ n+2-t+(t+1) by omega, hne]
    · intro i hi
      by_cases he : i.1 = e
      · have hp : i.2.val ≠ n+2-t := fun h => hi (Prod.ext he (Fin.ext h))
        have hcond : (n+3 ≤ i.2.val+t) ↔ n+3 ≤ i.2.val+(t+1) := by omega
        simp [frontier,ha,hcond,he]
      · simp [frontier,he]
  · have ha' : a e = false := by cases h : a e <;> simp_all
    let j : Link E n := (e,⟨t,ht⟩)
    refine ⟨j,?_,?_⟩
    · simp [frontier,j,ha',hne]
    · intro i hi
      by_cases he : i.1 = e
      · have hp : i.2.val ≠ t := fun h => hi (Prod.ext he (Fin.ext h))
        have hcond : (i.2.val < t) ↔ i.2.val < t+1 := by omega
        simp [frontier,ha',hcond,he]
      · simp [frontier,he]

theorem uniform_mask_original (a : Orientation E) (v : V) :
    assignedMask P (uniform a) (.inl v) = incomingMask P a (.inl v) := by
  classical
  have H (i : Fin 3) :
      Assigned P (uniform a) (.inl v) (⟨i.val,by have := i.isLt; omega⟩ : Fin 4) ↔
        SuppliesPort P a (.inl v) i := by
    cases he : P.link (.inl v) i with
    | none => simp [Assigned,SuppliesPort,atLabel,he,i.isLt]
    | some j =>
      have hx : atLabel P (.inl v) ⟨i.val,by have := i.isLt; omega⟩ = some (.inl j) := by
        simp [atLabel,i.isLt,he]
      simp only [Assigned,SuppliesPort,he,hx,Option.some.injEq,exists_eq_left',exists_eq_left]
      cases h : a j.1 <;> simp [assignmentSite,uniform,Supplies,h,eq_comm]
  simp only [assignedMask,incomingMask,H]

private theorem same_mask_of_agree (s : Site E V n) (o q : Link E n → Bool)
    (he : ∀ j, Incident H s j → o j = q j) :
    assignedMask P o s = assignedMask P q s := by
  classical
  have ht (i : Fin 4) : Assigned P o s i ↔ Assigned P q s i := by
    constructor
    · rintro ⟨x,hx,hd⟩
      refine ⟨x,hx,?_⟩
      cases x with
      | inr z => exact hd
      | inl j =>
        have hj : Incident H s j := by
          rw [← hd]
          exact assignment_incident P o j
        simpa [assignmentSite, he j hj] using hd
    · rintro ⟨x,hx,hd⟩
      refine ⟨x,hx,?_⟩
      cases x with
      | inr z => exact hd
      | inl j =>
        have hj : Incident H s j := by
          rw [← hd]
          exact assignment_incident P q j
        simpa [assignmentSite, he j hj] using hd
  simp only [assignedMask,ht]

theorem relay_supplied_legal (N : ReductionNumbering P) (o : Link E n → Bool)
    (e : E) (k : Fin (n+2))
    (h : ∃ j, assignmentSite (H := H) o (.inl j) = .inr (e,k)) :
    Local.Incoming (P.kind (.inr (e,k))) (assignedMask P o (.inr (e,k))) := by
  classical
  let s : Site E V n := .inr (e,k)
  have hk : P.kind s = 2 := N.relay_kind e k
  obtain ⟨j,hj⟩ := h
  have hi : Incident H s j := hj ▸ assignment_incident P o j
  obtain ⟨i,hi⟩ := N.toCompleteNumbering.everyLink s j hi
  let a : Fin 4 := ⟨i.val,by have := i.isLt; omega⟩
  have ha : Assigned P o s a :=
    ⟨.inl j,by simp [a,atLabel,i.isLt,hi],hj⟩
  have hp := (assigned_present_iff P o s a).mpr ha
  have hn : assignedMask P o s ≠ 0 := by
    intro he
    have hzero : Local.includes (0 : Local.Ports) a = false := by simp [Local.includes]
    rcases hp with h | h
    · have ha' := congrArg Fin.val h
      have hi' := i.isLt
      change i.val = 3 at ha'
      omega
    · rw [he,hzero] at h
      contradiction
  change Local.Incoming (P.kind s) (assignedMask P o s)
  rw [hk]
  exact ⟨absent_relay_port P N.toCompleteNumbering o s hk,hn⟩

/-- Every frontier along a legally reversed source edge is a legal
link orientation. At an original site its ports match one of the
endpoint source orientations; each relay already has an incoming
link before losing its old one. -/
theorem frontier_legal (N : ReductionNumbering P) (a b : Orientation E) (e : E)
    (ha : LegalOrientation P a) (hb : LegalOrientation P b)
    (hsame : ∀ i, i ≠ e → a i = b i) (t : ℕ) :
    ∀ s, Local.Incoming (P.kind s) (assignedMask P (frontier a b e t) s) := by
  intro s
  cases s with
  | inl v =>
    by_cases h : ∃ j : Link E n, j.1 = e ∧ Incident H (.inl v) j
    · obtain ⟨j,hje,hj⟩ := h
      by_cases hjval : frontier a b e t j = a e
      · have he (i : Link E n) (hi : Incident H (.inl v) i) :
            frontier a b e t i = uniform a i := by
          by_cases hie : i.1 = e
          · have htt := two_links_at_original H (hie.trans hje.symm) hi hj
            subst i
            simpa [uniform,hje] using hjval
          · simp [frontier,uniform,hie]
        rw [same_mask_of_agree P _ _ _ he, uniform_mask_original P]
        exact ha v
      · have he (i : Link E n) (hi : Incident H (.inl v) i) :
            frontier a b e t i = uniform b i := by
          by_cases hie : i.1 = e
          · have htt := two_links_at_original H (hie.trans hje.symm) hi hj
            subst i
            unfold frontier at hjval ⊢
            split at hjval
            · simp [uniform, hje, *]
            · exact (hjval (congrArg a hje)).elim
          · simp [frontier,uniform,hie,hsame i.1 hie]
        rw [same_mask_of_agree P _ _ _ he, uniform_mask_original P]
        exact hb v
    · have he (i : Link E n) (hi : Incident H (.inl v) i) :
          frontier a b e t i = uniform a i := by
        have hie : i.1 ≠ e := fun h' => h ⟨i,h',hi⟩
        simp [frontier,uniform,hie]
      rw [same_mask_of_agree P _ _ _ he, uniform_mask_original P]
      exact ha v
  | inr ek =>
    obtain ⟨f,k⟩ := ek
    let i : Link E n := (f,⟨k.val,by have := k.isLt; omega⟩)
    let j : Link E n := (f,⟨k.val+1,by have := k.isLt; omega⟩)
    have hi : right H i = (Sum.inr (f,k) : Site E V n) := by
      have hk := k.isLt
      simp [i,right,show k.val ≠ n+2 by omega]
    have hj : left H j = (Sum.inr (f,k) : Site E V n) := by simp [j,left]
    apply relay_supplied_legal P N _ f k
    by_cases hval : frontier a b e t i = true
    · exact ⟨i,by simp [assignmentSite,hval,hi]⟩
    · have hval' : frontier a b e t j = false := by
        by_cases hfe : f = e
        · subst f
          cases he : a e <;> cases he' : b e
          · simp [frontier,i,j,he,he']
          · simp [frontier,i,j,he,he'] at hval ⊢
            omega
          · simp [frontier,i,j,he,he'] at hval ⊢
            omega
          · simp [frontier,i,he,he'] at hval
        · have h : a f = false := by simpa [frontier,i,hfe] using hval
          simp [frontier,j,hfe,h]
      exact ⟨j,by simp [assignmentSite,hval',hj]⟩

/-- The entire chain reversal is a square route. -/
theorem source_step_square_route (N : ReductionNumbering P) (a b : Orientation E)
    (h : Step (LegalOrientation P) a b)
    (ca : LocalChoices P (uniform (n := n) a)) (cb : LocalChoices P (uniform (n := n) b)) :
    Relation.ReflTransGen (SquareFlip P)
      (glue P N.toCompleteNumbering (uniform a) ca) (glue P N.toCompleteNumbering (uniform b) cb) := by
  classical
  obtain ⟨ha,hb,e,hne,hsame⟩ := h
  let o (t : ℕ) : Link E n → Bool := frontier a b e t
  have hl (t : ℕ) (s : Site E V n) := frontier_legal P N a b e ha hb hsame t s
  let c (t : ℕ) : LocalChoices P (o t) := fun s =>
    ⟨Classical.choose ((Local.local_matching _ _).1.mpr (hl t s)),
      Classical.choose_spec ((Local.local_matching _ _).1.mpr (hl t s))⟩
  have hw (t : ℕ) (ht : t ≤ n+3) : Relation.ReflTransGen (SquareFlip P)
      (glue P N.toCompleteNumbering (o 0) (c 0)) (glue P N.toCompleteNumbering (o t) (c t)) := by
    induction t with
    | zero => exact .refl
    | succ t ih =>
      obtain ⟨j,hj,hrest⟩ := frontier_step a b e t (by omega : t < n+3) hne
      exact (ih (by omega)).trans
        (handoff_square_route P N.toCompleteNumbering (o t) (o (t+1)) j hj hrest (c t) (c (t+1)))
  have Hfirst : o 0 = uniform a := frontier_zero a b e
  have Hlast : o (n+3) = uniform b := frontier_end a b e hsame
  let c₀ : LocalChoices P (uniform a) := Hfirst ▸ c 0
  let c₁ : LocalChoices P (uniform b) := Hlast ▸ c (n+3)
  have h₀ : glue P N.toCompleteNumbering (o 0) (c 0) =
      glue P N.toCompleteNumbering (uniform a) c₀ := by
    generalize c 0 = w
    cases Hfirst
    rfl
  have h₁ : glue P N.toCompleteNumbering (o (n+3)) (c (n+3)) =
      glue P N.toCompleteNumbering (uniform b) c₁ := by
    generalize c (n+3) = w
    cases Hlast
    rfl
  have hroute := hw (n+3) le_rfl
  rw [h₀,h₁] at hroute
  exact ((same_orientation_square_route P N.toCompleteNumbering _ ca c₀).trans hroute).trans
    (same_orientation_square_route P N.toCompleteNumbering _ c₁ cb)

end PmrLogGap.Subdivision
