import P2_GroupLabelProximity.Proofs.Main

namespace BasisExchange.P2

open Finset

variable {E : Type} [DecidableEq E] {M : Matroid E}

inductive BasisWalk (M : Matroid E) : Finset E → Finset E → ℕ → Prop
  | nil {A} (base : M.IsBase (A : Set E)) : BasisWalk M A A 0
  | cons {A B C : Finset E} {r : ℕ} {e f : E}
      (base : M.IsBase (A : Set E)) (removed : e∈A) (fresh : f∉A)
      (replacement : B=insert f (A.erase e)) (tail : BasisWalk M B C r) :
      BasisWalk M A C (r+1)

theorem exchange_distance_triangle (A B C : Finset E) :
    (A\C).card≤(A\B).card+(B\C).card := by
  have sub : A\C⊆(A\B)∪(B\C) := by
    intro e he
    obtain ⟨a,c⟩ := mem_sdiff.mp he
    by_cases b : e∈B
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨b,c⟩))
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨a,b⟩))
  exact (card_le_card sub).trans (card_union_le _ _)

theorem BasisWalk.distance_le {A B : Finset E} {r : ℕ} (h : BasisWalk M A B r) :
    (A\B).card≤r := by
  induction h with
  | nil base => simp
  | @cons A T B r e f base removed fresh replacement tail ih =>
    have eq : A\T=({e} : Finset E) := by
      rw [replacement]
      ext z
      simp only [mem_sdiff,mem_insert,mem_erase,mem_singleton]
      constructor
      · rintro ⟨hz,no⟩
        by_contra ne
        exact no (.inr ⟨ne,hz⟩)
      · rintro rfl
        exact ⟨removed,fun h => h.elim (fun eq => fresh (eq ▸ removed)) (fun h => h.1 rfl)⟩
    have h := exchange_distance_triangle A T B
    rw [eq,card_singleton] at h
    omega


/-- A shortest basis exchange walk adds one new target element at
each step. Thus the combinatorial distance is precisely walk length. -/
theorem basisWalk_exact {A B : Finset E} (a : M.IsBase (A : Set E)) (b : M.IsBase (B : Set E)) :
    BasisWalk M A B (A\B).card := by
  suffices h : ∀ n (T : Finset E), (T\B).card=n → M.IsBase (T : Set E) →
      BasisWalk M T B n by exact h _ A rfl a
  intro n
  induction n with
  | zero =>
    intro T zero t
    have sub : T⊆B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)
    have eq := eq_of_subset_of_card_le sub (bases_card_eq b t).le
    subst T
    exact .nil b
  | succ n ih =>
    intro T rank t
    obtain ⟨e,he⟩ := card_pos.mp (show 0<(T\B).card by omega)
    obtain ⟨f,hf,base⟩ := t.exchange b (e := e) (by simpa only [mem_coe,mem_sdiff] using he)
    let U := insert f (T.erase e)
    have ubi : M.IsBase (U : Set E) := by simpa [U,coe_erase] using base
    have fB : f∈B := hf.1
    have fT : f∉T := hf.2
    have eq : U\B=(T\B).erase e := by
      ext z
      by_cases h : z=f
      · subst z
        simp [fB]
      · simp only [U,mem_sdiff,mem_insert,mem_erase,h,false_or]
        tauto
    have smaller : (U\B).card=n := by
      rw [eq,card_erase_of_mem he,rank]
      omega
    exact .cons t (mem_sdiff.mp he).1 fT rfl (ih U smaller ubi)

theorem feasible_exchange_path {ι : Type} {G : ι → Type} [∀ i, AddCommGroup (G i)]
    {A : Finset E} {s : Finset ι} {ψ : E → (i : ι) → G i} {f : (i : ι) → G i}
    (pos : 0<s.card) (start : M.IsBase (A : Set E)) (existsGood : ∃ B, Feasible M s ψ f B) :
    ∃ B r, Feasible M s ψ f B ∧ BasisWalk M A B r ∧
      r≤proximityBound s.card ∧ (∀ u, BasisWalk M A B u → r≤u) := by
  obtain ⟨B,good,close⟩ := group_label_proximity pos start existsGood
  exact ⟨B,(A\B).card,good,basisWalk_exact start good.1,close,fun u walk => walk.distance_le⟩

end BasisExchange.P2
