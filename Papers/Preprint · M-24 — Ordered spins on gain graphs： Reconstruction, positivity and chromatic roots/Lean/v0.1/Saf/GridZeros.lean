import Saf.RowTrials

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

/-- Polynomials in successively adjoined variables. The recursive
degree predicate is total degree, so specializing all preceding
variables does not increase the final univariate degree. -/
def GridPoly (R : Type*) : ℕ → Type _
  | 0 => R
  | n+1 => Polynomial (GridPoly R n)

instance gridPolyCommRing {R : Type*} [CommRing R] (n : ℕ) : CommRing (GridPoly R n) := by
  induction n with
  | zero => exact inferInstanceAs (CommRing R)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (CommRing (Polynomial (GridPoly R n)))

namespace GridPoly

variable {R : Type*} [Field R]

def TotalDegreeLE : {n : ℕ} → GridPoly R n → ℕ → Prop
  | 0, _, _ => True
  | n+1, P, d =>
    ∀ k, (P : Polynomial (GridPoly R n)).coeff k ≠ 0 →
      k ≤ d ∧ TotalDegreeLE ((P : Polynomial (GridPoly R n)).coeff k) (d-k)

noncomputable def evaluate : {n : ℕ} → (Fin n → R) → GridPoly R n →+* R
  | 0, _ => RingHom.id R
  | n+1, a => Polynomial.eval₂RingHom (evaluate (a ∘ Fin.castSucc)) (a (Fin.last n))

private def coordinates {Ω : Type*} (n : ℕ) :
    (Fin (n+1) → Ω) ≃ (Fin n → Ω) × Ω where
  toFun a := (a ∘ Fin.castSucc,a (Fin.last n))
  invFun a := Fin.lastCases a.2 a.1
  left_inv a := funext (fun i => Fin.lastCases (by simp) (fun j => by simp) i)
  right_inv a := Prod.ext (funext (fun i => by simp)) (by simp)

private theorem eval_coeff {n : ℕ} (P : GridPoly R (n+1)) (a : Fin n → R) (b : R) :
    evaluate (Fin.lastCases b a) P =
      ((P : Polynomial (GridPoly R n)).map (evaluate a)).eval b := by
  change Polynomial.eval₂ (evaluate ((Fin.lastCases b a) ∘ Fin.castSucc))
      (Fin.lastCases b a (Fin.last n)) P = _
  rw [show (Fin.lastCases b a ∘ Fin.castSucc) = a from funext (fun _ => by simp)]
  simp [Polynomial.eval_map]

/-- A nonzero univariate polynomial has at most its degree many
roots on an injectively labelled sampling grid. -/
theorem univariate_grid_bound {Ω : Type*} [Fintype Ω] (sample : Ω → R)
    (hs : Function.Injective sample) (P : R[X]) (hP : P ≠ 0) :
    Nat.card {a : Ω // P.eval (sample a) = 0} ≤ P.natDegree := by
  classical
  let f (a : {a : Ω // P.eval (sample a) = 0}) : P.roots.toFinset :=
    ⟨sample a.val,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr a.property)⟩
  have hf : Function.Injective f := fun a b e => Subtype.ext
    (hs (congrArg (fun x : P.roots.toFinset => x.val) e))
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))

/-- Schwartz–Zippel by finite counting. The inequality is written
after multiplying by one grid size, which also covers zero
variables and avoids probability denominators. -/
theorem grid_zero_bound {Ω : Type*} [Fintype Ω] (sample : Ω → R)
    (hs : Function.Injective sample) (n d : ℕ) (P : GridPoly R n)
    (hP : P ≠ 0) (hD : TotalDegreeLE P d) :
    Fintype.card Ω * Nat.card {a : Fin n → Ω // evaluate (sample ∘ a) P = 0} ≤
      d * (Fintype.card Ω)^n := by
  induction n generalizing d with
  | zero =>
    have hEmpty : IsEmpty {a : Fin 0 → Ω // evaluate (sample ∘ a) P = 0} :=
      ⟨fun a => hP a.property⟩
    letI := hEmpty
    simp [Nat.card_eq_zero_of_isEmpty]
  | succ n ih =>
    classical
    let Q : Polynomial (GridPoly R n) := P
    let k := Q.natDegree
    let lead := Q.coeff k
    have hLead : lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    obtain ⟨hk,hLeadDeg⟩ := hD k hLead
    let S := Fintype.card Ω
    let Bad := {a : Fin n → Ω // evaluate (sample ∘ a) lead = 0}
    let zeros (a : Fin n → Ω) := {b : Ω //
      (Q.map (evaluate (sample ∘ a))).eval (sample b) = 0}
    letI : Fintype Bad := Fintype.ofFinite _
    letI : ∀ a, Fintype (zeros a) := fun _ => Fintype.ofFinite _
    have hSum : Nat.card {a : Fin (n+1) → Ω // evaluate (sample ∘ a) P = 0} =
        ∑ a : Fin n → Ω, Nat.card (zeros a) := by
      let f : {a : Fin (n+1) → Ω // evaluate (sample ∘ a) P = 0} ≃ Σ a, zeros a :=
        { toFun := fun a =>
            ⟨a.val ∘ Fin.castSucc,⟨a.val (Fin.last n),by
              have h := a.property
              rw [← (coordinates n).left_inv a.val] at h
              change evaluate (sample ∘ Fin.lastCases (a.val (Fin.last n)) (a.val ∘ Fin.castSucc)) P = 0 at h
              have he : sample ∘ Fin.lastCases (a.val (Fin.last n)) (a.val ∘ Fin.castSucc) =
                  Fin.lastCases (sample (a.val (Fin.last n))) (sample ∘ (a.val ∘ Fin.castSucc)) :=
                funext (fun i => Fin.lastCases (by simp) (fun j => by simp) i)
              rwa [he,eval_coeff] at h⟩⟩
          invFun := fun a => ⟨Fin.lastCases a.2.val a.1,by
            have he : sample ∘ Fin.lastCases a.2.val a.1 =
                Fin.lastCases (sample a.2.val) (sample ∘ a.1) :=
              funext (fun i => Fin.lastCases (by simp) (fun j => by simp) i)
            rw [he,eval_coeff]
            exact a.2.property⟩
          left_inv := fun a => Subtype.ext ((coordinates n).left_inv a.val)
          right_inv := by
            rintro ⟨a,⟨b,hb⟩⟩
            have he : (Fin.lastCases b a ∘ Fin.castSucc) = a := funext (fun x => by simp)
            apply Sigma.ext he
            cases he
            exact heq_of_eq (Subtype.ext (by simp)) }
      rw [Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_sigma]
      simp [Nat.card_eq_fintype_card]
    have hLocal (a : Fin n → Ω) :
        Nat.card (zeros a) ≤ if evaluate (sample ∘ a) lead = 0 then S else k := by
      by_cases h : evaluate (sample ∘ a) lead = 0
      · rw [if_pos h]
        exact Nat.card_le_card_of_injective (fun b : zeros a => b.val) Subtype.val_injective
      · rw [if_neg h]
        have hnz : Q.map (evaluate (sample ∘ a)) ≠ 0 := by
          intro he
          apply h
          have he' := congrArg (fun f : R[X] => f.coeff k) he
          simpa [lead] using he'
        exact (univariate_grid_bound sample hs _ hnz).trans (Polynomial.natDegree_map_le _ _)
    have hTotal : (∑ a : Fin n → Ω, Nat.card (zeros a)) ≤ S*Nat.card Bad+k*S^n := by
      calc
        _ ≤ ∑ a : Fin n → Ω, if evaluate (sample ∘ a) lead = 0 then S else k :=
          Finset.sum_le_sum fun a _ => hLocal a
        _ ≤ ∑ a : Fin n → Ω, (if evaluate (sample ∘ a) lead = 0 then S else 0)+k :=
          Finset.sum_le_sum (fun a _ => by split <;> omega)
        _ = _ := by
          rw [Finset.sum_add_distrib,← Finset.sum_filter,Nat.card_eq_fintype_card,Fintype.card_subtype]
          simp [S,Bad,mul_comm]
    have hInd : S*Nat.card Bad ≤ (d-k)*S^n := ih (d-k) lead hLead hLeadDeg
    change S * Nat.card _ ≤ d*S^(n+1)
    rw [hSum]
    calc
      _ ≤ S*(S*Nat.card Bad+k*S^n) := Nat.mul_le_mul_left S hTotal
      _ ≤ S*((d-k)*S^n+k*S^n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hInd _)
      _ = _ := by rw [← Nat.add_mul,Nat.sub_add_cancel hk,pow_succ]; ring

end GridPoly
end Saf.Scalar
