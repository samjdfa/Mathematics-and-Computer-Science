import Saf.TrialSeparation

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {A V E G : Type*} [PartialOrder A] [Fintype A] [DecidableLE A]
  [Group G] [Fintype E] [Fintype V]
  (D : GainDigraph V E G) (A₀ : RightAction G A)
  {v : Anchors A → ℕ} (hv : ∀ a g, v (actedAnchors A₀ a g) = v a)

theorem totalCode_arc_residue (R₀ : ℕ) (hR₀ : Fintype.card E < R₀)
    (w : Anchors A → ℕ) (f : V → Marked v) :
    totalCode D A₀ hv (fun a => 1+R₀*w a) f % R₀ = (recordedArcs D A₀ hv f).card := by
  rw [totalCode_count,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  exact (Finset.card_le_univ _).trans_lt hR₀

/-- The integer bins recover the arc count by a maximum over
positive entries, prior to any reduction modulo p. -/
theorem decoded_arc_maximum (B R₀ R₁ bins MaxWeight : ℕ)
    (w : Anchors A → ℕ)
    (hR₀ : Fintype.card E < R₀) (hR₁ : Fintype.card E*MaxWeight < R₁)
    (hWeight : ∀ a, w a≤MaxWeight)
    (hB : 3*Fintype.card E < B)
    (hCarry : (Nat.card (Marked v))^(Fintype.card V)*2^(3*Fintype.card E) < 2^B)
    (hBins : Fintype.card E*Nat.card (Marked v) < bins)
    (hBase : ∀ a : Anchors A,
      (markedIntervalCount (v := v) (.inl a.val.1) (.inl a.val.2) : ZMod (B*(R₀*R₁))) =
        (B:ZMod (B*(R₀*R₁)))*(1+R₀*w a))
    (hFull : ∃ f : V → A, ∀ e, A₀.act (f (D.tail e)) (D.gain e)<f (D.head e)) :
    (∀ k, 0<foldedDigit B (R₀*R₁) bins k (scalarInteger D A₀ hv) →
        k%R₀≤Fintype.card E) ∧
      ∃ k, k%R₀=Fintype.card E ∧
        0<foldedDigit B (R₀*R₁) bins k (scalarInteger D A₀ hv) := by
  classical
  letI : Fintype (V → Marked v) := Fintype.ofFinite _
  let code := totalCode D A₀ hv (fun a => 1+R₀*w a)
  have hFold (k : ℕ) : foldedDigit B (R₀*R₁) bins k (scalarInteger D A₀ hv) =
      ∑ f : V → Marked v, if code f=k then 2^totalError D A₀ hv f else 0 :=
    scalar_folded_histogram D A₀ hv B R₀ R₁ bins MaxWeight w hR₀ hR₁ hWeight hB hCarry hBins hBase k
  constructor
  · intro k hk
    rw [hFold] at hk
    obtain ⟨f,hf⟩ : ∃ f, code f=k := by
      by_contra hn
      push_neg at hn
      simp [hn] at hk
    rw [← hf,totalCode_arc_residue D A₀ hv R₀ hR₀ w f]
    exact Finset.card_le_univ _
  · obtain ⟨f,hf⟩ := hFull
    let a : V → Marked v := fun x => .inl (f x)
    have hRec : recordedArcs D A₀ hv a=Finset.univ := by
      ext e
      simp [recordedArcs,a,markedAct,upper,lower,hf]
    refine ⟨code a,by rw [totalCode_arc_residue D A₀ hv R₀ hR₀ w a,hRec,Finset.card_univ],?_⟩
    rw [hFold]
    have hp : 0<2^totalError D A₀ hv a := by positivity
    exact hp.trans_le (by simpa using
      Finset.single_le_sum (f := fun f => if code f=code a then 2^totalError D A₀ hv f else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

/-- Equal integer values have equal arc maxima whenever their
assignments attain the bounds in the common target. -/
theorem arc_count_from_equal_folds {R₀ a b : ℕ} {U U' : ℕ → ℕ}
    (ha : ∀ k, 0<U k → k%R₀≤a) (hb : ∀ k, 0<U' k → k%R₀≤b)
    (ha' : ∃ k, k%R₀=a ∧ 0<U k) (hb' : ∃ k, k%R₀=b ∧ 0<U' k)
    (he : U=U') : a=b := by
  subst U'
  obtain ⟨k,hk,hpk⟩ := ha'
  obtain ⟨l,hl,hpl⟩ := hb'
  exact le_antisymm (hk ▸ hb k hpk) (hl ▸ ha l hpl)

theorem decoded_polynomials_eq {R₀ : ℕ} {R : Type*} [Semiring R] (h : ℕ → R) (e : ℕ)
    (P Q : R[X])
    (hP : ∀ z, P.coeff z=h (e+R₀*z)) (hQ : ∀ z, Q.coeff z=h (e+R₀*z)) : P=Q := by
  ext z
  exact (hP z).trans (hQ z).symm

end Saf.Scalar
