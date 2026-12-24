import P1_PrescribedSubsets.Proofs.Routes
/-! Distance for unrestricted symmetric exchanges is additive on direct sums. -/
namespace BasisExchange.P1.Serial
open Set Matroid Obstruction
variable {E D : Type} {M : Matroid E} {N : Matroid D} {n m : ℕ}
  {A B X U V : Set E} {C H Z P Q : Set D}
set_option maxHeartbeats 1500000

theorem walk_bases (w : Walk M A B n U V) : M.IsBase U ∧ M.IsBase V := by
  cases w with
  | start a b => exact ⟨a,b⟩
  | step _ _ _ _ _ a b => exact ⟨a,b⟩

theorem walk_origins (w : Walk M A B n U V) : M.IsBase A ∧ M.IsBase B := by
  induction w with
  | start a b => exact ⟨a,b⟩
  | step _ _ _ _ _ _ _ ih => exact ih

theorem project_walk {A B U V : Set (E ⊕ D)} (w : Walk (M.sum N) A B n U V) :
    ∃ r s, n = r+s ∧ Walk M (Sum.inl ⁻¹' A) (Sum.inl ⁻¹' B) r (Sum.inl ⁻¹' U) (Sum.inl ⁻¹' V)
      ∧ Walk N (Sum.inr ⁻¹' A) (Sum.inr ⁻¹' B) s (Sum.inr ⁻¹' U) (Sum.inr ⁻¹' V) := by
  induction w with
  | start a b =>
    rw [sum_isBase_iff] at a b
    exact ⟨0,0,rfl,.start a.1 b.1,.start a.2 b.2⟩
  | @step n U V a b U' V' w ha hb hu hv hU hV ih =>
    obtain ⟨r,s,hn,h₁,h₂⟩ := ih
    rw [sum_isBase_iff] at hU hV
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have e₁ : Sum.inl ⁻¹' U' = insert b ((Sum.inl ⁻¹' U) \ {a}) := by ext; simp [hu]
        have e₂ : Sum.inl ⁻¹' V' = insert a ((Sum.inl ⁻¹' V) \ {b}) := by ext; simp [hv]
        have e₃ : Sum.inr ⁻¹' U' = Sum.inr ⁻¹' U := by ext; simp [hu]
        have e₄ : Sum.inr ⁻¹' V' = Sum.inr ⁻¹' V := by ext; simp [hv]
        rw [e₃,e₄]
        exact ⟨r+1,s,by omega,.step h₁ ha hb e₁ e₂ hU.1 hV.1,h₂⟩
      | inr b =>
        have he : Sum.inl ⁻¹' U' = (Sum.inl ⁻¹' U) \ {a} := by ext; simp [hu]
        have ht := hU.1.eq_of_subset_isBase (walk_bases h₁).1 (by rw [he]; exact diff_subset)
        have h : a ∈ Sum.inl ⁻¹' U' := ht.symm ▸ (show a ∈ Sum.inl ⁻¹' U from ha.1)
        rw [he] at h
        exact (h.2 rfl).elim
    | inr a =>
      cases b with
      | inl b =>
        have he : Sum.inr ⁻¹' U' = (Sum.inr ⁻¹' U) \ {a} := by ext; simp [hu]
        have ht := hU.2.eq_of_subset_isBase (walk_bases h₂).1 (by rw [he]; exact diff_subset)
        have h : a ∈ Sum.inr ⁻¹' U' := ht.symm ▸ (show a ∈ Sum.inr ⁻¹' U from ha.1)
        rw [he] at h
        exact (h.2 rfl).elim
      | inr b =>
        have e₁ : Sum.inr ⁻¹' U' = insert b ((Sum.inr ⁻¹' U) \ {a}) := by ext; simp [hu]
        have e₂ : Sum.inr ⁻¹' V' = insert a ((Sum.inr ⁻¹' V) \ {b}) := by ext; simp [hv]
        have e₃ : Sum.inl ⁻¹' U' = Sum.inl ⁻¹' U := by ext; simp [hu]
        have e₄ : Sum.inl ⁻¹' V' = Sum.inl ⁻¹' V := by ext; simp [hv]
        rw [e₃,e₄]
        exact ⟨r,s+1,by omega,h₁,.step h₂ ha hb e₁ e₂ hU.2 hV.2⟩

theorem walk_left (w : Walk M A B n U V) (hc : N.IsBase C) (hh : N.IsBase H) :
    Walk (M.sum N) (joinSets A C) (joinSets B H) n (joinSets U C) (joinSets V H) := by
  induction w with
  | start a b =>
    apply Walk.start <;> simp only [sum_isBase_iff,join_left,join_right] <;> exact ⟨by assumption,by assumption⟩
  | @step n U V a b U' V' w ha hb hu hv hU hV ih =>
    apply Walk.step (a := Sum.inl a) (b := Sum.inl b) ih
    · simpa [joinSets] using ha
    · simpa [joinSets] using hb
    · ext (j|j) <;> simp [hu,joinSets]
    · ext (j|j) <;> simp [hv,joinSets]
    · simpa only [sum_isBase_iff,join_left,join_right] using And.intro hU hc
    · simpa only [sum_isBase_iff,join_left,join_right] using And.intro hV hh

theorem add_walk (w : Walk M A B n U V) (t : Walk N C H m P Q) :
    Walk (M.sum N) (joinSets A C) (joinSets B H) (n+m) (joinSets U P) (joinSets V Q) := by
  induction t with
  | start a b => exact walk_left w a b
  | @step k P Q a b P' Q' t ha hb hu hv hU hV ih =>
    apply Walk.step (a := Sum.inr a) (b := Sum.inr b) ih
    · simpa [joinSets] using ha
    · simpa [joinSets] using hb
    · ext (j|j) <;> simp [hu,joinSets]
    · ext (j|j) <;> simp [hv,joinSets]
    · simpa only [sum_isBase_iff,join_left,join_right] using And.intro (walk_bases w).1 hU
    · simpa only [sum_isBase_iff,join_left,join_right] using And.intro (walk_bases w).2 hV

def Distance (M : Matroid E) (A B X : Set E) (n : ℕ) : Prop :=
  (∃ Y ⊆ B \ A, Walk M A B n ((A \ X) ∪ Y) ((B \ Y) ∪ X)) ∧
  ∀ m Y, Y ⊆ B \ A → Walk M A B m ((A \ X) ∪ Y) ((B \ Y) ∪ X) → n ≤ m

theorem add_distance (h : Distance M A B X n) (k : Distance N C H Z m) :
    Distance (M.sum N) (joinSets A C) (joinSets B H) (joinSets X Z) (n+m) := by
  constructor
  · obtain ⟨Y,hy,hw⟩ := h.1
    obtain ⟨T,ht,tw⟩ := k.1
    refine ⟨joinSets Y T,?_,?_⟩
    · rintro (a|a) <;> simp [joinSets]
      · exact fun hh => hy hh
      · exact fun hh => ht hh
    · have h₁ : (joinSets A C \ joinSets X Z) ∪ joinSets Y T = joinSets ((A \ X) ∪ Y) ((C \ Z) ∪ T) := by
        ext (a|a) <;> simp [joinSets]
      have h₂ : (joinSets B H \ joinSets Y T) ∪ joinSets X Z = joinSets ((B \ Y) ∪ X) ((H \ T) ∪ Z) := by
        ext (a|a) <;> simp [joinSets]
      rw [h₁,h₂]; exact add_walk hw tw
  · intro l Y hy hw
    obtain ⟨r,s,he,hr,hs⟩ := project_walk hw
    have h₁ := preimage_mono (f := Sum.inl) hy
    have h₂ := preimage_mono (f := Sum.inr) hy
    simp only [preimage_union,preimage_diff,join_left,join_right] at h₁ h₂ hr hs
    rw [he]
    exact Nat.add_le_add (h.2 r _ h₁ hr) (k.2 s _ h₂ hs)
end BasisExchange.P1.Serial
