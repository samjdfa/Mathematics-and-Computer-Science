import PmrLogGap.SweepDirectedPaths

namespace PmrLogGap.Boundary

variable {E V : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]

/-- Direct only the non-common internal edges. A first matching
edge goes from left to right and a second matching edge from
right to left. -/
def SuffixArc (l r : E → V) (Z : Finset V) (M N : Finset E) (x y : Z) : Prop :=
  ∃ e, (e∈M \\ N ∧ l e=x.val ∧ r e=y.val) ∨
    (e∈N \\ M ∧ r e=x.val ∧ l e=y.val)

def SuffixMarked (l r : E → V) (Z : Finset V) (M N : Finset E)
    (dM dN : V → Prop) (x : Z) : Prop :=
  dM x.val ∨ dN x.val ∨
    ∃ e∈M ∪ N, Touches l r x.val e ∧ (l e∉Z ∨ r e∉Z)

theorem incident_unique (l r : E → V) (d : V → Prop) [DecidablePred d]
    (M : Finset E) (hM : CoversExactly l r d M) {e f : E} {x : V}
    (he : e∈M) (hf : f∈M) (hx : Touches l r x e) (hy : Touches l r x f) : e=f := by
  have h : (incident l r M x).card≤1 := by rw [hM]; split <;> decide
  exact Finset.card_le_one.mp h e (Finset.mem_filter.mpr ⟨he,hx⟩) f (Finset.mem_filter.mpr ⟨hf,hy⟩)

theorem incident_present (l r : E → V) (d : V → Prop) [DecidablePred d]
    (M : Finset E) (hM : CoversExactly l r d M) {e : E} {x : V}
    (he : e∈M) (hx : Touches l r x e) : ¬ d x := by
  intro hd
  have h : 0<(incident l r M x).card := Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hx⟩⟩
  rw [hM,if_pos hd] at h
  omega

theorem suffix_arc_functional (l r : E → V) (Z : Finset V) (M N : Finset E)
    (side : V → Bool) (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    {x y y' : Z} (h : SuffixArc l r Z M N x y) (h' : SuffixArc l r Z M N x y') : y=y' := by
  obtain ⟨e,he|he⟩ := h <;> obtain ⟨f,hf|hf⟩ := h'
  · have heq := incident_unique l r dM M hM (Finset.mem_sdiff.mp he.1).1
      (Finset.mem_sdiff.mp hf.1).1 (Or.inl he.2.1) (Or.inl hf.2.1)
    subst f
    exact Subtype.ext (he.2.2.symm.trans hf.2.2)
  · have hBad : true=false := (hL e).symm.trans
      ((congrArg side (he.2.1.trans hf.2.1.symm)).trans (hR f))
    contradiction
  · have hBad : false=true := (hR e).symm.trans
      ((congrArg side (he.2.1.trans hf.2.1.symm)).trans (hL f))
    contradiction
  · have heq := incident_unique l r dN N hN (Finset.mem_sdiff.mp he.1).1
      (Finset.mem_sdiff.mp hf.1).1 (Or.inr he.2.1) (Or.inr hf.2.1)
    subst f
    exact Subtype.ext (he.2.2.symm.trans hf.2.2)

theorem suffix_arc_reverse (l r : E → V) (Z : Finset V) (M N : Finset E) (x y : Z) :
    SuffixArc l r Z M N x y ↔ SuffixArc l r Z N M y x := by
  constructor <;> rintro ⟨e,⟨h,hL,hR⟩|⟨h,hL,hR⟩⟩
  all_goals first | exact ⟨e,Or.inr ⟨h,hR,hL⟩⟩ | exact ⟨e,Or.inl ⟨h,hR,hL⟩⟩

/-- An unmarked vertex is either on a common internal edge
and contributes no directed disagreement edge, or has both a
predecessor and a successor. -/
theorem unmarked_suffix_balance (l r : E → V) (Z : Finset V) (M N : Finset E)
    (side : V → Bool) (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (x : Z) (hMark : ¬ SuffixMarked l r Z M N dM dN x) :
    (∃ y, SuffixArc l r Z M N y x) ↔ (∃ y, SuffixArc l r Z M N x y) := by
  classical
  have hm : ¬ dM x := fun h => hMark (Or.inl h)
  have hn : ¬ dN x := fun h => hMark (Or.inr (Or.inl h))
  have hM₁ : (incident l r M x).card=1 := by rw [hM,if_neg hm]
  have hN₁ : (incident l r N x).card=1 := by rw [hN,if_neg hn]
  obtain ⟨em,hem⟩ := Finset.card_pos.mp (by omega : 0<(incident l r M x).card)
  obtain ⟨en,hen⟩ := Finset.card_pos.mp (by omega : 0<(incident l r N x).card)
  obtain ⟨hemM,hemX⟩ := Finset.mem_filter.mp hem
  obtain ⟨henN,henX⟩ := Finset.mem_filter.mp hen
  have hInside (e : E) (he : e∈M ∪ N) (hx : Touches l r x e) : l e∈Z ∧ r e∈Z := by
    constructor <;> by_contra hn
    · exact hMark (Or.inr (Or.inr ⟨e,he,hx,Or.inl hn⟩))
    · exact hMark (Or.inr (Or.inr ⟨e,he,hx,Or.inr hn⟩))
  by_cases hSame : em=en
  · subst en
    have hNo {y z : Z} (h : SuffixArc l r Z M N y z) (hx : y=x ∨ z=x) : False := by
      obtain ⟨e,he|he⟩ := h
      · have hX : Touches l r x e := hx.elim (fun h => Or.inl (h ▸ he.2.1))
          (fun h => Or.inr (h ▸ he.2.2))
        have he₁ := Finset.mem_sdiff.mp he.1
        exact he₁.2 ((incident_unique l r dM M hM hemM he₁.1 hemX hX) ▸ henN)
      · have hX : Touches l r x e := hx.elim (fun h => Or.inr (h ▸ he.2.1))
          (fun h => Or.inl (h ▸ he.2.2))
        have he₁ := Finset.mem_sdiff.mp he.1
        exact he₁.2 ((incident_unique l r dN N hN henN he₁.1 henX hX) ▸ hemM)
    exact ⟨fun ⟨y,h⟩ => (hNo h (Or.inr rfl)).elim,fun ⟨y,h⟩ => (hNo h (Or.inl rfl)).elim⟩
  · have hEm : em∈M \\ N := Finset.mem_sdiff.mpr ⟨hemM,fun he =>
      hSame (incident_unique l r dN N hN he henN hemX henX)⟩
    have hEn : en∈N \\ M := Finset.mem_sdiff.mpr ⟨henN,fun he =>
      hSame (incident_unique l r dM M hM hemM he hemX henX)⟩
    obtain ⟨hmL,hmR⟩ := hInside em (Finset.mem_union_left _ hemM) hemX
    obtain ⟨hnL,hnR⟩ := hInside en (Finset.mem_union_right _ henN) henX
    have hSides : (l em=x.val ∧ l en=x.val) ∨ (r em=x.val ∧ r en=x.val) := by
      rcases hemX with h|h <;> rcases henX with h'|h'
      · exact Or.inl ⟨h,h'⟩
      · have := (hL em).symm.trans ((congrArg side (h.trans h'.symm)).trans (hR en))
        contradiction
      · have := (hR em).symm.trans ((congrArg side (h.trans h'.symm)).trans (hL en))
        contradiction
      · exact Or.inr ⟨h,h'⟩
    rcases hSides with ⟨hmx,hnx⟩|⟨hmx,hnx⟩
    · exact iff_of_true ⟨⟨r en,hnR⟩,en,Or.inr ⟨hEn,rfl,hnx⟩⟩
        ⟨⟨r em,hmR⟩,em,Or.inl ⟨hEm,hmx,rfl⟩⟩
    · exact iff_of_true ⟨⟨l em,hmL⟩,em,Or.inl ⟨hEm,rfl,hmx⟩⟩
        ⟨⟨l en,hnL⟩,en,Or.inr ⟨hEn,hnx,rfl⟩⟩

/-- A marked vertex has at most one internal disagreement
neighbor: if either matching is absent or uses a crossing edge,
the two required internal partners cannot both be present. -/
theorem marked_suffix_no_through_arc (l r : E → V) (Z : Finset V) (M N : Finset E)
    (side : V → Bool) (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    {x y z : Z} (hMark : SuffixMarked l r Z M N dM dN x)
    (hi : SuffixArc l r Z M N y x) (ho : SuffixArc l r Z M N x z) : False := by
  have noMark (e f : E) (he : e∈M) (hf : f∈N)
      (hE : Touches l r x e) (hF : Touches l r x f)
      (heZ : l e∈Z ∧ r e∈Z) (hfZ : l f∈Z ∧ r f∈Z) : False := by
    rcases hMark with hd | hd | ⟨g,hg,hx,hCross⟩
    · exact (incident_present l r dM M hM he hE) hd
    · exact (incident_present l r dN N hN hf hF) hd
    · rcases Finset.mem_union.mp hg with hg|hg
      · have hg' := incident_unique l r dM M hM hg he hx hE
        rw [hg'] at hCross
        exact hCross.elim (fun h => h heZ.1) (fun h => h heZ.2)
      · have hg' := incident_unique l r dN N hN hg hf hx hF
        rw [hg'] at hCross
        exact hCross.elim (fun h => h hfZ.1) (fun h => h hfZ.2)
  obtain ⟨e,⟨he,hE₁,hE₂⟩|⟨he,hE₁,hE₂⟩⟩ := hi <;>
    obtain ⟨f,⟨hf,hF₁,hF₂⟩|⟨hf,hF₁,hF₂⟩⟩ := ho
  · have := (hR e).symm.trans ((congrArg side (hE₂.trans hF₁.symm)).trans (hL f))
    contradiction
  · exact noMark e f (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp hf).1 (Or.inr hE₂) (Or.inr hF₁)
      ⟨hE₁.symm ▸ y.property,hE₂.symm ▸ x.property⟩ ⟨hF₂.symm ▸ z.property,hF₁.symm ▸ x.property⟩
  · exact noMark f e (Finset.mem_sdiff.mp hf).1 (Finset.mem_sdiff.mp he).1 (Or.inl hF₁) (Or.inl hE₂)
      ⟨hF₁.symm ▸ x.property,hF₂.symm ▸ z.property⟩ ⟨hE₂.symm ▸ x.property,hE₁.symm ▸ y.property⟩
  · have := (hL e).symm.trans ((congrArg side (hE₂.trans hF₁.symm)).trans (hR f))
    contradiction

/-- The marked components with disagreement edges are closed,
simple alternating paths between marked vertices, with all
interior vertices unmarked. Isolated marks need no replacement. -/
theorem marked_suffix_source_component (l r : E → V) (Z : Finset V) (M N : Finset E)
    (side : V → Bool) (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (dM dN : V → Prop) [DecidablePred dM] [DecidablePred dN]
    (hM : CoversExactly l r dM M) (hN : CoversExactly l r dN N)
    (x : Z) (hx : SuffixMarked l r Z M N dM dN x)
    (hOut : ∃ y, SuffixArc l r Z M N x y) :
    ∃ n, ∃ vertex : Fin (n+1) → Z,
      0<n ∧ vertex 0=x ∧ Function.Injective vertex ∧
      SuffixMarked l r Z M N dM dN (vertex (Fin.last n)) ∧
      (∀ i : Fin n, SuffixArc l r Z M N (vertex i.castSucc) (vertex i.succ)) ∧
      (∀ i : Fin (n+1), 0<i.val → i.val<n → ¬ SuffixMarked l r Z M N dM dN (vertex i)) ∧
      ∀ a b, SuffixArc l r Z M N a b → (a∈Set.range vertex ↔ b∈Set.range vertex) := by
  classical
  let P := SuffixArc l r Z M N
  let next (a : Z) : Option Z := if h : ∃ b, P a b then some (Classical.choose h) else none
  have hNext (a b : Z) : next a=some b ↔ P a b := by
    unfold next
    split
    · rename_i h
      have he := Classical.choose_spec h
      exact ⟨fun he' => Option.some.inj he' ▸ he,fun hb =>
        congrArg some (suffix_arc_functional l r Z M N side hL hR dM dN hM hN he hb)⟩
    · rename_i h
      exact iff_of_false (by simp) (fun hb => h ⟨b,hb⟩)
  have hBij (a b c : Z) (ha : next a=some c) (hb : next b=some c) : a=b :=
    suffix_arc_functional l r Z N M side hL hR dN dM hN hM
      ((suffix_arc_reverse l r Z M N a c).mp ((hNext a c).mp ha))
      ((suffix_arc_reverse l r Z M N b c).mp ((hNext b c).mp hb))
  have hSource (a : Z) : next a≠some x := fun he =>
    marked_suffix_no_through_arc l r Z M N side hL hR dM dN hM hN hx
      ((hNext a x).mp he) (Classical.choose_spec hOut)
  letI : Fintype Z := Z.fintypeCoeSort
  obtain ⟨n,vertex,_,hStart,hInj,hEnd,hStep,hClosed⟩ := finite_partial_source_path next x hBij hSource
  have hPos : 0<n := by
    by_contra hn
    have he : Fin.last n=0 := Fin.ext (by have := Nat.eq_zero_of_not_pos hn; simp_all)
    rw [he,hStart] at hEnd
    obtain ⟨y,hy⟩ := hOut
    rw [(hNext x y).mpr hy] at hEnd
    contradiction
  have hEndMarked : SuffixMarked l r Z M N dM dN (vertex (Fin.last n)) := by
    by_contra hm
    let j : Fin n := ⟨n-1,by omega⟩
    have hj : j.succ=Fin.last n := Fin.ext (by dsimp [j]; omega)
    have hi := (hNext _ _).mp (hStep j)
    rw [hj] at hi
    obtain ⟨y,hy⟩ := (unmarked_suffix_balance l r Z M N side hL hR dM dN hM hN _ hm).mp ⟨_,hi⟩
    rw [(hNext _ _).mpr hy] at hEnd
    contradiction
  refine ⟨n,vertex,hPos,hStart,hInj,hEndMarked,fun i => (hNext _ _).mp (hStep i),?_ ,
    fun a b h => hClosed a b ((hNext a b).mpr h)⟩
  intro i hi hn hm
  let j : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
  let k : Fin n := ⟨i.val,hn⟩
  have hj : j.succ=i := Fin.ext (by dsimp [j]; omega)
  have hk : k.castSucc=i := Fin.ext rfl
  have h₁ := (hNext _ _).mp (hStep j)
  have h₂ := (hNext _ _).mp (hStep k)
  rw [hj] at h₁
  rw [hk] at h₂
  exact marked_suffix_no_through_arc l r Z M N side hL hR dM dN hM hN hm h₁ h₂

end PmrLogGap.Boundary
