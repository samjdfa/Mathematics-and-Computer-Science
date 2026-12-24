import PmrLogGap.SweepShortenedUnion

open scoped BigOperators

namespace PmrLogGap.Boundary

variable {E V : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]

/-- The marked vertices are exactly the suffix endpoints of
retained crossing edges and the vertices deleted in either
matching. -/
def suffixMarks (l r : E → V) (Z : Finset V) (cross : Finset E)
    (deleted : Finset V) : Finset V := by
  let endpoint (e : E) := if l e∈Z then l e else r e
  exact cross.image endpoint ∪ (deleted∩Z)

theorem suffixMarks_card (l r : E → V) (Z : Finset V) (cross : Finset E)
    (deleted : Finset V) (C u : ℕ) (hc : cross.card≤2*C) (hd : deleted.card≤u) :
    (suffixMarks l r Z cross deleted).card≤2*C+u := by
  classical
  unfold suffixMarks
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans hc)
      ((Finset.card_le_card (Finset.inter_subset_left)).trans hd))

theorem suffixMarks_subset (l r : E → V) (Z : Finset V) (cross : Finset E)
    (deleted : Finset V) (hc : ∀ e∈cross, l e∈Z ∨ r e∈Z) :
    suffixMarks l r Z cross deleted⊆Z := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    by_cases h : l e∈Z
    · simpa [h]
    · simpa [h] using (hc e he).resolve_left h
  · exact (Finset.mem_inter.mp hx).2

/-- A suffix guess specifies a partner mark or isolation. For
equal-colored partners it specifies one genuine suffix vertex as
the artificial path's interior. Separate paths have disjoint
interiors and no interior can be a mark. -/
structure SuffixGuess (Z marks : Finset V) (left : V → Bool) where
  partner : marks → Option (marks × Option Z)
  symmetric : ∀ x y m, partner x=some (y,m) → partner y=some (x,m)
  distinct : ∀ x y m, partner x=some (y,m) → x≠y
  parity : ∀ x y m, partner x=some (y,m) →
    (m=none ↔ left x.val≠left y.val)
  interior_shore : ∀ x y j, partner x=some (y,some j) → left j.val≠left x.val
  interior_unmarked : ∀ x y j, partner x=some (y,some j) → j.val∉marks
  interior_unique : ∀ x y x' y' j,
    partner x=some (y,some j) → partner x'=some (y',some j) → x'=x ∨ x'=y

theorem suffix_guess_count (Z marks : Finset V) (left : V → Bool) (n m : ℕ)
    (hn : 2≤n) (hZ : Z.card≤n) (hMarks : marks.card≤n) (hm : marks.card≤m) :
    Nat.card (SuffixGuess Z marks left)≤n^(3*m) := by
  classical
  have hInj : Function.Injective (SuffixGuess.partner (Z := Z) (marks := marks) (left := left)) := by
    intro a b he
    cases a
    cases b
    cases he
    rfl
  have h := Nat.card_le_card_of_injective _ hInj
  have hCard : Nat.card (marks → Option (marks × Option Z)) =
      (marks.card*(Z.card+1)+1)^marks.card := by
    simp [Nat.card_fun,Nat.card_prod,Nat.card_option,Nat.card_eq_fintype_card]
  rw [hCard] at h
  have hBase : marks.card*(Z.card+1)+1≤n^3 := by
    have h' := Nat.mul_le_mul hMarks (Nat.add_le_add_right hZ 1)
    have h₁ : n*(n+1)+1≤n^3 := by
      have hN : 0≤n-2 := Nat.zero_le _
      have hEq : n-2+2=n := Nat.sub_add_cancel hn
      nlinarith [Nat.mul_le_mul_left (n*n) hn]
    omega
  calc
    _ ≤ (marks.card*(Z.card+1)+1)^marks.card := h
    _ ≤ (n^3)^marks.card := Nat.pow_le_pow_left hBase _
    _ ≤ (n^3)^m := Nat.pow_le_pow_right (by positivity) hm
    _ = _ := by rw [← pow_mul]

/-- Each artificial edge of a suffix guess either directly joins
opposite marks, or joins a mark to the single designated interior. -/
def SuffixGuess.ShortAdj {Z marks : Finset V} {left : V → Bool} (D : SuffixGuess Z marks left)
    (u v : V) : Prop :=
  (∃ x y : marks, D.partner x=some (y,none) ∧ u=x.val ∧ v=y.val) ∨
  (∃ x y : marks, ∃ a : Z, D.partner x=some (y,some a) ∧
    ((u=x.val ∧ v=a.val) ∨ (u=a.val ∧ v=x.val)))

theorem SuffixGuess.shortAdj_symmetric {Z marks : Finset V} {left : V → Bool}
    (D : SuffixGuess Z marks left) : Symmetric D.ShortAdj := by
  intro x y h
  rcases h with ⟨a,b,hab,rfl,rfl⟩|⟨a,b,j,hab,h⟩
  · exact Or.inl ⟨b,a,D.symmetric a b none hab,rfl,rfl⟩
  · exact Or.inr ⟨a,b,j,hab,h.elim (fun ⟨he,hf⟩ => Or.inr ⟨hf,he⟩)
      (fun ⟨he,hf⟩ => Or.inl ⟨hf,he⟩)⟩

theorem SuffixGuess.shortAdj_opposite {Z marks : Finset V} {left : V → Bool}
    (D : SuffixGuess Z marks left) (x y : V) (h : D.ShortAdj x y) : left x≠left y := by
  rcases h with ⟨a,b,hab,rfl,rfl⟩|⟨a,b,j,hab,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact (D.parity a b none hab).mp rfl
  · exact (D.interior_shore a b j hab).symm
  · exact D.interior_shore a b j hab

def SuffixGuess.kept {Z marks : Finset V} {left : V → Bool} (D : SuffixGuess Z marks left) :
    Finset V := by
  let inner (x : marks) : Finset V :=
    match D.partner x with
    | some (_,some a) => {a.val}
    | _ => ∅
  exact marks ∪ Finset.univ.biUnion inner

theorem SuffixGuess.kept_subset {Z marks : Finset V} {left : V → Bool} (D : SuffixGuess Z marks left)
    (hm : marks⊆Z) : D.kept⊆Z := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact hm hx
  · obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hx
    cases h : D.partner a with
    | none => simp [h] at ha
    | some b =>
      obtain ⟨b,o⟩ := b
      cases o with
      | none => simp [h] at ha
      | some j => have he : x=j.val := by simpa [h] using ha
                  exact he.symm ▸ j.property

end PmrLogGap.Boundary
