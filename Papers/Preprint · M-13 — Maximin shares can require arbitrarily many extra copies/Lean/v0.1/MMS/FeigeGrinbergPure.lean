import MMS.FeigeGrinbergReference

namespace MMS.FG

namespace FillerTriple

private theorem mass_of_permutation (ell : ℕ) {B C : List Kind}
    (h : B.Perm C) : bundleWeight ell B = bundleWeight ell C :=
  (h.map (weight ell)).sum_eq

private theorem top_main_triple (a b c : Kind)
    (ha : levelOf a=0) (hb : levelOf b=0) (hc : levelOf c=0)
    (h₁ : mainResidue a ≠ 0) (h₂ : mainResidue b ≠ 0) (h₃ : mainResidue c ≠ 0)
    (hR : (mainResidue a=3 ∧ mainResidue b=3 ∧ mainResidue c=3) ∨
      [mainResidue a,mainResidue b,mainResidue c].Perm [2,2,5]) :
    [a,b,c].Perm [.A 0,.A 0,.A 0] ∨ [a,b,c].Perm [.S 0,.S 0,.L 0] := by
  have hR' : (mainResidue a=3 ∧ mainResidue b=3 ∧ mainResidue c=3) ∨
      ([mainResidue a,mainResidue b,mainResidue c].count 2=2 ∧
        [mainResidue a,mainResidue b,mainResidue c].count 5=1) := by
    rcases hR with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by simpa using (List.perm_iff_count.mp h) 2,
        by simpa using (List.perm_iff_count.mp h) 5⟩
  clear hR
  cases a <;> cases b <;> cases c <;>
    simp_all [levelOf,mainResidue,List.count_cons] <;>
    first
    | exact Or.inl List.Perm.rfl
    | exact Or.inr List.Perm.rfl
    | exact Or.inr (List.Perm.cons _ (List.Perm.swap _ _ _))
    | exact Or.inr ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))

private theorem ordered_intermediate_triple (k : ℕ) (a b c : Kind)
    (ha : levelOf a=k) (hb : levelOf b=k+1) (hc : levelOf c=k+1)
    (h₁ : mainResidue a ≠ 0) (h₂ : mainResidue b ≠ 0) (h₃ : mainResidue c ≠ 0)
    (hR : (mainResidue a=3 ∧ mainResidue b=3 ∧ mainResidue c=3) ∨
      [mainResidue a,mainResidue b,mainResidue c].Perm [2,2,5]) :
    [a,b,c].Perm [.A k,.A (k+1),.A (k+1)] ∨
      [a,b,c].Perm [.S k,.S (k+1),.L (k+1)] ∨
      [a,b,c].Perm [.L k,.S (k+1),.S (k+1)] := by
  have hR' : (mainResidue a=3 ∧ mainResidue b=3 ∧ mainResidue c=3) ∨
      ([mainResidue a,mainResidue b,mainResidue c].count 2=2 ∧
        [mainResidue a,mainResidue b,mainResidue c].count 5=1) := by
    rcases hR with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by simpa using (List.perm_iff_count.mp h) 2,
        by simpa using (List.perm_iff_count.mp h) 5⟩
  clear hR
  cases a <;> cases b <;> cases c <;>
    simp_all [levelOf,mainResidue,List.count_cons] <;>
    first
    | exact Or.inl List.Perm.rfl
    | exact Or.inr (Or.inl List.Perm.rfl)
    | exact Or.inr (Or.inr List.Perm.rfl)
    | exact Or.inr (Or.inl (List.Perm.cons _ (List.Perm.swap _ _ _)))

theorem top_permutation (ell : ℕ) (a : FillerTriple) (hHead : a.head=.top)
    (h₁ : mainResidue a.first ≠ 0) (h₂ : mainResidue a.second ≠ 0) (h₃ : mainResidue a.third ≠ 0)
    (hw : bundleWeight ell a.items=W ell) (hLevels : a.ExactLevels) :
    a.items.Perm (topEntry false).items ∨ a.items.Perm (topEntry true).items := by
  have hf : filler a.head=true := by simp [hHead,filler]
  have hr := (filler_triple_levels ell a.head a.first a.second a.third hf h₁ h₂ h₃ hw).1
  have hl : levelOf a.first=0 ∧ levelOf a.second=0 ∧ levelOf a.third=0 := by
    simpa [ExactLevels,hHead] using hLevels
  rcases top_main_triple a.first a.second a.third hl.1 hl.2.1 hl.2.2 h₁ h₂ h₃ hr with hp | hq
  · exact Or.inl (by simpa [items,topEntry,hHead] using List.Perm.cons Kind.top hp)
  · exact Or.inr (by simpa [items,topEntry,hHead] using List.Perm.cons Kind.top hq)

/-- The actual, possibly unordered, intermediate triple is a
permutation of one of the three manuscript bundle types. -/
theorem intermediate_permutation (ell k : ℕ) (a : FillerTriple) (hHead : a.head=.inter k)
    (h₁ : mainResidue a.first ≠ 0) (h₂ : mainResidue a.second ≠ 0) (h₃ : mainResidue a.third ≠ 0)
    (hw : bundleWeight ell a.items=W ell) (hLevels : a.ExactLevels) :
    a.items.Perm (ap k) ∨ a.items.Perm (sq k) ∨ a.items.Perm (lq k) := by
  let X := [a.first,a.second,a.third]
  let lev (g : Kind) := (levelOf g : ℤ)
  have hl : (X.map lev).Perm [(k:ℤ),(k:ℤ)+1,(k:ℤ)+1] := by
    simpa [ExactLevels,hHead,X,lev] using hLevels
  obtain ⟨Y,hYX,hY⟩ := map_lift lev X _ hl
  have hLen : Y.length=3 := by simpa [X] using hYX.length_eq
  obtain ⟨b,c,d,rfl⟩ : ∃ b c d, Y=[b,c,d] := by
    cases Y with
    | nil => simp at hLen
    | cons b Y =>
      cases Y with
      | nil => simp at hLen
      | cons c Y =>
        cases Y with
        | nil => simp at hLen
        | cons d Y =>
          have hZ : Y.length=0 := by simp at hLen; omega
          exact ⟨b,c,d,by rw [List.eq_nil_of_length_eq_zero hZ]⟩
  have hMain (g : Kind) (hg : g ∈ [b,c,d]) : mainResidue g ≠ 0 := by
    have hu := hYX.mem_iff.mp hg
    simp only [X,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hb : levelOf b=k := by simpa [lev] using congrArg List.head? hY
  have hc : levelOf c=k+1 := by
    have hh := congrArg (fun l : List ℤ => l.tail.head?) hY
    simp [lev] at hh
    omega
  have hd : levelOf d=k+1 := by
    have hh := congrArg (fun l : List ℤ => l.tail.tail.head?) hY
    simp [lev] at hh
    omega
  have hReorder : a.items.Perm [.inter k,b,c,d] := by
    simpa [items,hHead,X] using List.Perm.cons (Kind.inter k) hYX.symm
  have hW : bundleWeight ell [.inter k,b,c,d]=W ell := (mass_of_permutation ell hReorder).symm.trans hw
  have hres := (filler_triple_levels ell (.inter k) b c d rfl
    (hMain b (by simp)) (hMain c (by simp)) (hMain d (by simp)) hW).1
  rcases ordered_intermediate_triple k b c d hb hc hd (hMain b (by simp))
      (hMain c (by simp)) (hMain d (by simp)) hres with hp | hq | hq
  · exact Or.inl (hReorder.trans (List.Perm.cons _ hp))
  · exact Or.inr (Or.inl (hReorder.trans (List.Perm.cons _ hq)))
  · exact Or.inr (Or.inr (hReorder.trans (List.Perm.cons _ hq)))

theorem top_group_of_permutation {ell : ℕ} {τ topQ : Bool} {B : List Kind}
    (h : B.Perm (topEntry topQ).items) (hv : share ell ≤ bundleValue ell τ B) :
    τ=topQ := by
  have he := (h.map (value ell τ)).sum_eq
  change bundleValue ell τ B = bundleValue ell τ (topEntry topQ).items at he
  rw [he] at hv
  cases topQ
  · exact (top_eligibility ell τ).1.mp hv
  · exact (top_eligibility ell τ).2.mp hv

theorem intermediate_group_of_permutation {ell k : ℕ} {τ qKind : Bool} {B : List Kind}
    (h : if qKind then B.Perm (sq k) ∨ B.Perm (lq k) else B.Perm (ap k))
    (hv : share ell ≤ bundleValue ell τ B) :
    τ=eligibleGroup k qKind := by
  have transport (C : List Kind) (h : B.Perm C) : share ell ≤ bundleValue ell τ C :=
    (h.map (value ell τ)).sum_eq ▸ hv
  cases qKind
  · have h : B.Perm (ap k) := h
    exact group_of_intermediate (B := ap k) (qKind := false) rfl (transport _ h)
  · have h : B.Perm (sq k) ∨ B.Perm (lq k) := h
    rcases h with h | h
    · exact group_of_intermediate (B := sq k) (qKind := true) (Or.inl rfl) (transport _ h)
    · exact group_of_intermediate (B := lq k) (qKind := true) (Or.inr rfl) (transport _ h)

end FillerTriple
end MMS.FG
