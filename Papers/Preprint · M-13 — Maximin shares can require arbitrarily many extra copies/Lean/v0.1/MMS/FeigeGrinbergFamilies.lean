import MMS.FeigeGrinbergObstruction

open scoped BigOperators

namespace MMS.FG

private theorem balance_from_counts {n x₀ x₁ : ℕ} (group : Fin n → Bool)
    (h₀ : ((Finset.univ : Finset (Fin n)).filter (fun i => group i=false)).card=x₀)
    (h₁ : ((Finset.univ : Finset (Fin n)).filter (fun i => group i=true)).card=x₁)
    (hx₀ : x₀≤x₁+1) (hx₁ : x₁≤x₀+1) :
    ∀ τ, ((Finset.univ : Finset (Fin n)).filter (fun i => group i=τ)).card≤
      ((Finset.univ : Finset (Fin n)).filter (fun i => group i= !τ)).card+1 := by
  intro τ
  cases τ
  · simpa [h₀,h₁] using hx₀
  · simpa [h₀,h₁] using hx₁

/-- At the exact power-family population, every balanced assignment
of the two valuation groups fails without a copy. -/
theorem power_family_no_copy (ell x₀ x₁ : ℕ) (he : 1≤ell)
    (hx₀ : x₀≤x₁+1) (hx₁ : x₁≤x₀+1) :
    let n := 4*2^ell-2
    ∀ group : Fin n → Bool,
      ((Finset.univ : Finset (Fin n)).filter (fun i => group i=false)).card=x₀ →
      ((Finset.univ : Finset (Fin n)).filter (fun i => group i=true)).card=x₁ →
      ¬ ∃ B : Fin n → Finset (Original ell (2^ell) 0),
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ i, share ell≤∑ x ∈ B i, value ell (group i) x.1 := by
  intro n group h₀ h₁
  have hPow := (power_family_bounds ell he).1
  exact balanced_no_copy ell (2^ell) 0 he hPow le_rfl (by simp [n]) (Or.inl rfl) group
    (balance_from_counts group h₀ h₁ hx₀ hx₁)

/-- The rounded-population family has the same obstruction with
its exact parameters and padding. The single-copy theorem uses
this same labelled instance. -/
theorem floor_family_no_copy (n x₀ x₁ : ℕ) (hn : 14≤n)
    (hx₀ : x₀≤x₁+1) (hx₁ : x₁≤x₀+1) :
    let b := (n+2)/4
    let Δ := n-(4*b-2)
    ∃ ell, 1≤ell ∧ 2^(ell-1)<b ∧ b≤2^ell ∧
      ∀ group : Fin n → Bool,
        ((Finset.univ : Finset (Fin n)).filter (fun i => group i=false)).card=x₀ →
        ((Finset.univ : Finset (Fin n)).filter (fun i => group i=true)).card=x₁ →
        ¬ ∃ B : Fin n → Finset (Original ell b Δ),
          Pairwise (fun i j => Disjoint (B i) (B j)) ∧
          ∀ i, share ell≤∑ x ∈ B i, value ell (group i) x.1 := by
  dsimp only
  obtain ⟨ell,hb,he,hLow,hHigh,hPad,hPop⟩ := general_family_parameters n hn
  refine ⟨ell,he,hLow,hHigh,fun group h₀ h₁ => ?_⟩
  exact balanced_no_copy ell ((n+2)/4) (n-(4*((n+2)/4)-2)) he hLow hHigh
    (by simpa using hPop) (Or.inr ⟨hb,hPad⟩) group (balance_from_counts group h₀ h₁ hx₀ hx₁)

/-- No choice of 4b−2 recipients from the reported pool can
succeed if neither valuation group has 3b−2 available members. -/
theorem power_family_recipient_pool {I : Type*} [Fintype I] [DecidableEq I]
    (ell : ℕ) (he : 1≤ell) (group : I → Bool)
    (hCap : ∀ τ, ((Finset.univ : Finset I).filter (fun i => group i=τ)).card≤3*2^ell-3)
    (chosen : Finset I) (hN : chosen.card=4*2^ell-2) :
    ¬ ∃ B : chosen → Finset (Original ell (2^ell) 0),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ i, share ell≤∑ x ∈ B i, value ell (group i.val) x.1 := by
  classical
  have hSub (τ : Bool) :
      ((Finset.univ : Finset chosen).filter (fun i => group i.val=τ)).card≤
        ((Finset.univ : Finset I).filter (fun i => group i=τ)).card := by
    let A := (Finset.univ : Finset chosen).filter (fun i => group i.val=τ)
    let B := (Finset.univ : Finset I).filter (fun i => group i=τ)
    let f (i : A) : B := ⟨i.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp i.property).2⟩⟩
    have hi : Function.Injective f := fun i j h =>
      Subtype.ext (Subtype.ext (congrArg Subtype.val h))
    simpa [A,B] using Fintype.card_le_of_injective f hi
  exact no_copy_with_group_caps ell (2^ell) 0 he (power_family_bounds ell he).1 le_rfl
    (by simpa using hN) (group ∘ Subtype.val) (fun τ => (hSub τ).trans (hCap τ))

end MMS.FG
