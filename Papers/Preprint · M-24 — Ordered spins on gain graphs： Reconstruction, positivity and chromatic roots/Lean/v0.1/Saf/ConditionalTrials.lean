import Saf.ExtraBlock
import Saf.TrialWindows

open scoped BigOperators

namespace Saf.Scalar

variable {Ω : Type*} [Fintype Ω]

/-- A failure condition at stage j depends on the earlier trial
history and on the new independent draw only. -/
def TrialFailure (bad : ∀ j : ℕ, (Fin j → Ω) → Ω → Prop) :
    ∀ j, (Fin j → Ω) → Prop
  | 0,_ => True
  | j+1,a => TrialFailure bad j (a ∘ Fin.castSucc) ∧
      bad j (a ∘ Fin.castSucc) (a (Fin.last j))

noncomputable def failureCount (bad : ∀ j : ℕ, (Fin j → Ω) → Ω → Prop) (j : ℕ) :=
  Nat.card {a : Fin j → Ω // TrialFailure bad j a}

private def trialSnoc {j : ℕ} (a : Fin j → Ω) (b : Ω) : Fin (j+1) → Ω :=
  Fin.lastCases b a

private theorem snoc_prefix {j : ℕ} (a : Fin j → Ω) (b : Ω) :
    trialSnoc a b ∘ Fin.castSucc = a := by
  funext i
  simp [trialSnoc]

private theorem snoc_last {j : ℕ} (a : Fin j → Ω) (b : Ω) :
    trialSnoc a b (Fin.last j) = b := by simp [trialSnoc]

private def failureFamily (bad : ∀ j : ℕ, (Fin j → Ω) → Ω → Prop) (j : ℕ) :
    {a : Fin (j+1) → Ω // TrialFailure bad (j+1) a} ≃
      (Σ a : {a : Fin j → Ω // TrialFailure bad j a}, {b : Ω // bad j a.val b}) where
  toFun a := ⟨⟨a.val ∘ Fin.castSucc,a.property.1⟩,⟨a.val (Fin.last j),a.property.2⟩⟩
  invFun d := ⟨trialSnoc d.1.val d.2.val,by
    change TrialFailure bad j (_ ∘ Fin.castSucc) ∧ bad j (_ ∘ Fin.castSucc) _
    rw [snoc_prefix,snoc_last]
    exact ⟨d.1.property,d.2.property⟩⟩
  left_inv a := Subtype.ext (funext (fun i => Fin.lastCases
    (by simp [trialSnoc]) (fun k => by simp [trialSnoc]) i))
  right_inv d := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := d
    have he := snoc_prefix a b
    apply Sigma.ext (Subtype.ext he)
    cases he
    exact heq_of_eq (Subtype.ext (snoc_last a b))

/-- Counting complete histories gives the product bound used by
successive conditioning, with no independence condition on the
earlier-window offsets. -/
theorem successive_half_bound (bad : ∀ j : ℕ, (Fin j → Ω) → Ω → Prop)
    (r : ℕ)
    (hHalf : ∀ j < r, ∀ a : Fin j → Ω, 2*Nat.card {b : Ω // bad j a b} ≤ Fintype.card Ω) :
    2^r * failureCount bad r ≤ (Fintype.card Ω)^r := by
  classical
  have aux (j : ℕ) (hj : j ≤ r) :
      2^j * failureCount bad j ≤ (Fintype.card Ω)^j := by
    induction j with
    | zero =>
      unfold failureCount
      letI : Unique {a : Fin 0 → Ω // TrialFailure bad 0 a} :=
        ⟨⟨fun i => Fin.elim0 i,trivial⟩,fun a => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
      simp
    | succ j ih =>
      let A := {a : Fin j → Ω // TrialFailure bad j a}
      letI : Fintype A := Fintype.ofFinite _
      letI : ∀ a : A, Fintype {b : Ω // bad j a.val b} := fun _ => Fintype.ofFinite _
      have he : failureCount bad (j+1) = ∑ a : A, Nat.card {b : Ω // bad j a.val b} := by
        rw [failureCount,Nat.card_congr (failureFamily bad j),Nat.card_eq_fintype_card,Fintype.card_sigma]
        simp
      have hstep : 2*failureCount bad (j+1) ≤ Fintype.card Ω*failureCount bad j := by
        rw [he,Finset.mul_sum]
        calc
          _ ≤ ∑ _a : A, Fintype.card Ω := Finset.sum_le_sum
            (fun a _ => hHalf j (by omega) a.val)
          _ = _ := by simp [failureCount,A,Nat.card_eq_fintype_card,mul_comm]
      calc
        2^(j+1)*failureCount bad (j+1) = 2^j*(2*failureCount bad (j+1)) := by rw [pow_succ,mul_assoc]
        _ ≤ 2^j*(Fintype.card Ω*failureCount bad j) := Nat.mul_le_mul_left _ hstep
        _ = (2^j*failureCount bad j)*Fintype.card Ω := by ac_rfl
        _ ≤ (Fintype.card Ω)^j*Fintype.card Ω := Nat.mul_le_mul_right _ (ih (by omega))
        _ = (Fintype.card Ω)^(j+1) := (pow_succ _ _).symm
  exact aux r le_rfl

/-- The union bound for all presentations uses the cardinality
of actual common full histories. The finite bound has the exact
2^(−λ) slack on a uniformly sampled trial sequence. -/
theorem simultaneous_collision_bound {I : Type*} [Fintype I]
    (r λ H : ℕ) (hI : Fintype.card I ≤ H^2) (hR : 2^λ*H^2 ≤ 2^r)
    (bad : I → ∀ j : ℕ, (Fin j → Ω) → Ω → Prop)
    (hHalf : ∀ i j, j < r → ∀ a : Fin j → Ω,
      2*Nat.card {b : Ω // bad i j a b} ≤ Fintype.card Ω) :
    2^λ*Nat.card {a : Fin r → Ω // ∃ i, TrialFailure (bad i) r a} ≤ (Fintype.card Ω)^r := by
  classical
  let F := {a : Fin r → Ω // ∃ i, TrialFailure (bad i) r a}
  let U := (Σ i, {a : Fin r → Ω // TrialFailure (bad i) r a})
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype U := Fintype.ofFinite _
  let f (a : F) : U := ⟨Classical.choose a.property,⟨a.val,Classical.choose_spec a.property⟩⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun d : U => d.2.val) h)
  have hCard : Nat.card F ≤ ∑ i, failureCount (bad i) r := by
    have h' : Nat.card F ≤ Nat.card U := Nat.card_le_card_of_injective f hf
    have hU : Nat.card U = ∑ i, failureCount (bad i) r := by
      letI : ∀ i, Fintype {a : Fin r → Ω // TrialFailure (bad i) r a} := fun _ => Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card,show Fintype.card U = _ from Fintype.card_sigma]
      simp [failureCount,Nat.card_eq_fintype_card]
    exact hU ▸ h'
  have hTotal : 2^r*Nat.card F ≤ H^2*(Fintype.card Ω)^r := by
    calc
      _ ≤ 2^r*∑ i, failureCount (bad i) r := Nat.mul_le_mul_left _ hCard
      _ = ∑ i, 2^r*failureCount (bad i) r := Finset.mul_sum ..
      _ ≤ ∑ _i : I, (Fintype.card Ω)^r :=
        Finset.sum_le_sum (fun i _ => successive_half_bound (bad i) r (hHalf i))
      _ ≤ _ := by simp; exact Nat.mul_le_mul_right _ hI
  have hu : 2^r*(2^λ*Nat.card F) ≤ 2^r*(Fintype.card Ω)^r := by
    calc
      _ = 2^λ*(2^r*Nat.card F) := by ac_rfl
      _ ≤ 2^λ*(H^2*(Fintype.card Ω)^r) := Nat.mul_le_mul_left _ hTotal
      _ = (2^λ*H^2)*(Fintype.card Ω)^r := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hR
  exact Nat.le_of_mul_le_mul_left hu (by positivity)

end Saf.Scalar
