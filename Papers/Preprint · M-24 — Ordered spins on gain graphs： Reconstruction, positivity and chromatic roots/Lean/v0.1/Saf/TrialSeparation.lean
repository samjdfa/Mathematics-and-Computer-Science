import Saf.ProductCollisions
import Saf.ScalarDecoder

open scoped BigOperators
open Polynomial

namespace Saf.Scalar

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {n p S : ℕ} [Fact p.Prime]

/-- The actual unordered outcome needed from the trials is that
distinct component inventories yield distinct normalized products.
All ordered bad input pairs are covered by the finite union count. -/
theorem normalized_trial_separation
    (P : I → MvPolynomial (Fin n) (ZMod p)) (degree : I → ℕ) (a : I → ZMod p)
    (r λ H : ℕ) (hR : 0<r) (hS : 0<S)
    (hSize : Fintype.card J ≤ H) (hSlack : 2^λ*H^2≤2^r)
    (hDegree : ∀ i, 0<degree i ∧ degree i≤r ∧ 2*degree i≤S)
    (hHom : ∀ i s, s ∈ (P i).support → (∑ k, s k)=degree i)
    (hIndependent : ∀ c : I → ZMod p, (∑ i, c i • P i)=0 → ∀ i, c i=0)
    (hUnit : ∀ i, a i≠0)
    (presentation : J → List I) (hCount : ∀ j i, (presentation j).count i<p) :
    let product (w : Fin r → Fin n → Fin S) (j : J) :=
      trialProduct r (normalizedTrialTerm P degree a r (extendTrials S hS w)) (presentation j)
    2^λ * Nat.card {w : Fin r → Fin n → Fin S //
      ∃ i j, ¬ (presentation i).Perm (presentation j) ∧ product w i=product w j} ≤ (S^n)^r := by
  classical
  let PairIndex := {u : J×J // ¬ (presentation u.1).Perm (presentation u.2)}
  letI : Fintype PairIndex := Fintype.ofFinite _
  have hCard : Fintype.card PairIndex≤H^2 := by
    calc
      _ ≤ Fintype.card (J×J) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = Fintype.card J^2 := by simp [pow_two]
      _ ≤ H^2 := Nat.pow_le_pow_left hSize _
  have hPair (u : PairIndex) := normalized_pair_history P degree a r hR hS hDegree hHom
    hIndependent hUnit (presentation u.val.1) (presentation u.val.2)
    (hCount u.val.1) (hCount u.val.2) u.property
  choose bad hHalf hEvent using hPair
  have hUnion := simultaneous_collision_bound r λ H hCard hSlack bad
    (fun i j hj w => by simpa [Fintype.card_fun] using hHalf i j hj w)
  let product (w : Fin r → Fin n → Fin S) (j : J) :=
    trialProduct r (normalizedTrialTerm P degree a r (extendTrials S hS w)) (presentation j)
  let F := {w : Fin r → Fin n → Fin S //
    ∃ i j, ¬ (presentation i).Perm (presentation j) ∧ product w i=product w j}
  let U := {w : Fin r → Fin n → Fin S // ∃ i, TrialFailure (bad i) r w}
  let lift (w : F) : U := ⟨w.val,by
    obtain ⟨i,j,hne,he⟩ := w.property
    exact ⟨⟨(i,j),hne⟩,hEvent ⟨(i,j),hne⟩ w.val he⟩⟩
  have hle : Nat.card F≤Nat.card U :=
    Nat.card_le_card_of_injective lift (fun _ _ h => Subtype.ext (congrArg Subtype.val h))
  have hp := Nat.mul_le_mul_left (2^λ) hle
  exact hp.trans (by simpa [U,Fintype.card_fun] using hUnion)

theorem separating_trial_sample
    (P : I → MvPolynomial (Fin n) (ZMod p)) (degree : I → ℕ) (a : I → ZMod p)
    (r λ H : ℕ) (hR : 0<r) (hS : 0<S) (hLambda : 0<λ)
    (hSize : Fintype.card J ≤ H) (hSlack : 2^λ*H^2≤2^r)
    (hDegree : ∀ i, 0<degree i ∧ degree i≤r ∧ 2*degree i≤S)
    (hHom : ∀ i s, s ∈ (P i).support → (∑ k, s k)=degree i)
    (hIndependent : ∀ c : I → ZMod p, (∑ i, c i • P i)=0 → ∀ i, c i=0)
    (hUnit : ∀ i, a i≠0)
    (presentation : J → List I) (hCount : ∀ j i, (presentation j).count i<p) :
    ∃ w : Fin r → Fin n → Fin S, ∀ i j,
      trialProduct r (normalizedTrialTerm P degree a r (extendTrials S hS w)) (presentation i) =
        trialProduct r (normalizedTrialTerm P degree a r (extendTrials S hS w)) (presentation j) →
      (presentation i).Perm (presentation j) := by
  classical
  let product (w : Fin r → Fin n → Fin S) (j : J) :=
    trialProduct r (normalizedTrialTerm P degree a r (extendTrials S hS w)) (presentation j)
  have hBound := normalized_trial_separation P degree a r λ H hR hS hSize hSlack
    hDegree hHom hIndependent hUnit presentation hCount
  change 2^λ * Nat.card {w : Fin r → Fin n → Fin S //
    ∃ i j, ¬ (presentation i).Perm (presentation j) ∧ product w i=product w j} ≤ (S^n)^r at hBound
  by_contra h
  push_neg at h
  let f (w : Fin r → Fin n → Fin S) :
      {w : Fin r → Fin n → Fin S //
        ∃ i j, ¬ (presentation i).Perm (presentation j) ∧ product w i=product w j} :=
    ⟨w,by
      obtain ⟨i,j,he,hne⟩ := h w
      exact ⟨i,j,hne,he⟩⟩
  have hAll := Nat.card_le_card_of_injective f (fun _ _ he => congrArg Subtype.val he)
  rw [Nat.card_eq_fintype_card] at hAll
  simp only [Fintype.card_fun,Fintype.card_fin] at hAll
  have hTot : 0<(S^n)^r := by positivity
  have hBig : 2≤2^λ := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤λ by omega)
  have ht := (Nat.mul_le_mul_left _ hAll).trans hBound
  have hTwice := (Nat.mul_le_mul_right ((S^n)^r) hBig).trans ht
  omega

end Saf.Scalar
