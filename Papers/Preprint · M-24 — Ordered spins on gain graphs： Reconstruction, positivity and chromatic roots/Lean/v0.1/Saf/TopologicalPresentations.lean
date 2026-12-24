import Saf.ActualComponents

open scoped BigOperators

namespace Saf.Scalar

variable {V E G : Type*} [Group G] [Fintype V] [Fintype E]

/-- A finite ranked input can use all of its own rows, with no
ties. Count predecessors in the lexicographic order of the given
rank and any bijection to the finite vertex indices. -/
theorem topological_numbering (D : RankedDigraph V E G) :
    ∃ ρ : V ≃ Fin (Fintype.card V), ∀ e, ρ (D.digraph.tail e)<ρ (D.digraph.head e) := by
  classical
  let ev := Fintype.equivFin V
  let before (x y : V) := D.rank x<D.rank y ∨ D.rank x=D.rank y ∧ ev x<ev y
  have hirr (x : V) : ¬ before x x := by simp [before]
  have htrans {a b c : V} (hab : before a b) (hbc : before b c) : before a c := by
    rcases hab with h | ⟨h,h'⟩ <;> rcases hbc with h₁ | ⟨h₁,h₂⟩
    · exact Or.inl (lt_trans h h₁)
    · exact Or.inl (h₁ ▸ h)
    · exact Or.inl (h.symm ▸ h₁)
    · exact Or.inr ⟨h.trans h₁,lt_trans h' h₂⟩
  have hTotal (a b : V) (hne : a≠b) : before a b ∨ before b a := by
    rcases lt_trichotomy (D.rank a) (D.rank b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_or_gt_of_ne (fun he => hne (ev.injective he)) with h' | h'
      · exact Or.inl (Or.inr ⟨h,h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm,h'⟩)
    · exact Or.inr (Or.inl h)
  let P (x : V) := (Finset.univ : Finset V).filter (fun y => before y x)
  have hSmall (x : V) : (P x).card < Fintype.card V := by
    calc
      _ ≤ ((Finset.univ : Finset V).erase x).card := Finset.card_le_card (fun y hy =>
        Finset.mem_erase.mpr ⟨fun he => hirr x (he ▸ (Finset.mem_filter.mp hy).2),Finset.mem_univ _⟩)
      _ < _ := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ]
        have hp := Fintype.card_pos_iff.mpr ⟨x⟩
        omega
  let row (x : V) : Fin (Fintype.card V) := ⟨(P x).card,hSmall x⟩
  have hStrict (x y : V) (h : before x y) : row x<row y := by
    apply Finset.card_lt_card
    have hSub : P x⊆P y := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,htrans (Finset.mem_filter.mp hz).2 h⟩
    have hNe : P x≠P y := fun he => hirr x (Finset.mem_filter.mp (he.symm ▸
      (show x ∈ P y from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2
    exact lt_of_le_of_ne hSub hNe
  have hInj : Function.Injective row := by
    intro a b he
    by_contra hn
    rcases hTotal a b hn with h | h
    · exact (ne_of_lt (hStrict a b h)) he
    · exact (ne_of_lt (hStrict b a h)) he.symm
  let ρ := Equiv.ofBijective row
    ⟨hInj,Fintype.surjective_of_injective_of_card_le row hInj (by simp)⟩
  exact ⟨ρ,fun e => hStrict _ _ (Or.inl (D.increases e))⟩

theorem topological_row_encoding (D : RankedDigraph V E G) (L : ℕ)
    (h : Fintype.card V≤L) :
    ∃ f : RowEncoding D.digraph L, Function.Injective f.row := by
  obtain ⟨ρ,hρ⟩ := topological_numbering D
  exact ⟨⟨fun x => Fin.castLE h (ρ x),fun _ => 1,fun e => hρ e⟩,
    fun x y he => ρ.injective (Fin.ext (congrArg Fin.val he))⟩

abbrev ForwardPair (N : ℕ) := {ij : Fin N × Fin N // ij.1<ij.2}

private noncomputable def forwardSuccEquiv (N : ℕ) : ForwardPair (N+1) ≃ ForwardPair N ⊕ Fin N := by
  classical
  let f (a : ForwardPair (N+1)) : ForwardPair N ⊕ Fin N :=
    if h : a.val.2.val<N then
      .inl ⟨(⟨a.val.1.val,by have := a.property; omega⟩,⟨a.val.2.val,h⟩),a.property⟩
    else .inr ⟨a.val.1.val,by have := a.val.2.isLt; have := a.property; omega⟩
  let g (a : ForwardPair N ⊕ Fin N) : ForwardPair (N+1) :=
    a.elim (fun a => ⟨(a.val.1.castSucc,a.val.2.castSucc),a.property⟩)
      (fun i => ⟨(i.castSucc,Fin.last N),i.isLt⟩)
  refine ⟨f,g,?_,?_⟩
  · intro a
    by_cases ha : a.val.2.val<N
    · simp [f,g,ha,Fin.castSucc]
    · have hLast : a.val.2=Fin.last N := Fin.ext (by have := a.val.2.isLt; dsimp [Fin.last]; omega)
      simp [f,g,ha,hLast]
  · rintro (a | i)
    · simp [f,g,a.val.2.isLt]
    · simp [f,g,Fin.last]

theorem forwardPair_card (N : ℕ) : Nat.card (ForwardPair N)=N.choose 2 := by
  induction N with
  | zero => simp [ForwardPair,Nat.card_eq_zero_of_isEmpty]
  | succ N ih =>
    rw [Nat.card_congr (forwardSuccEquiv N),Nat.card_sum,ih,Nat.card_eq_fintype_card,
      Fintype.card_fin,Nat.choose_succ_succ,Nat.choose_one_right]
    omega

/-- A numbered presentation gives one absent-or-labelled arc
choice per forward pair. A presentation of smaller order uses
the initial rows and ignores all other entries. -/
structure NumberedPresentation (N : ℕ) (G : Type*) where
  order : Fin N
  labels : ForwardPair N → Option G

instance [Fintype G] (N : ℕ) : Fintype (NumberedPresentation N G) :=
  Fintype.ofEquiv (Fin N × (ForwardPair N → Option G))
    ⟨fun x => ⟨x.1,x.2⟩,fun x => (x.order,x.labels),fun _ => rfl,fun _ => rfl⟩

theorem numbered_presentation_count [Fintype G] (N : ℕ) :
    Fintype.card (NumberedPresentation N G)=N*(Fintype.card G+1)^(N.choose 2) := by
  classical
  have h := Fintype.card_congr
    (show NumberedPresentation N G ≃ Fin N × (ForwardPair N → Option G) from
      ⟨fun x => (x.order,x.labels),fun x => ⟨x.1,x.2⟩,fun _ => rfl,fun _ => rfl⟩)
  simpa [Fintype.card_fun,← Nat.card_eq_fintype_card,forwardPair_card,add_comm] using h

def NumberedPresentation.vertices {N : ℕ} (P : NumberedPresentation N G) :=
  Fin (P.order.val+1)

def NumberedPresentation.toForwardPair {N : ℕ} (P : NumberedPresentation N G)
    (a : ForwardPair (P.order.val+1)) : ForwardPair N :=
  ⟨(Fin.castLE P.order.isLt a.val.1,Fin.castLE P.order.isLt a.val.2),a.property⟩

def NumberedPresentation.arcs {N : ℕ} (P : NumberedPresentation N G) :=
  {a : ForwardPair (P.order.val+1) // (P.labels (P.toForwardPair a)).isSome}

def NumberedPresentation.digraph {N : ℕ} (P : NumberedPresentation N G) :
    GainDigraph P.vertices P.arcs G where
  tail e := e.val.val.1
  head e := e.val.val.2
  gain e := (P.labels (P.toForwardPair e.val)).get e.property

def NumberedPresentation.ranked {N : ℕ} (P : NumberedPresentation N G) :
    RankedDigraph P.vertices P.arcs G :=
  ⟨P.digraph,Fin.val,fun e => e.val.property⟩

end Saf.Scalar
