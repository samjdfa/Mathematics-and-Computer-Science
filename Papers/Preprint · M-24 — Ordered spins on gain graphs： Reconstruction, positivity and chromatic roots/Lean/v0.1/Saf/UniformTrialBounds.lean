import Saf.UniformTrialTarget

open scoped BigOperators

namespace Saf.Scalar

universe u
variable {G : Type*} [Group G] [Fintype G]

private theorem le_two_power (n : ℕ) : n≤2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0<(2:ℕ)^n := by positivity
    rw [pow_succ]
    omega

theorem forwardPair_card_bound (N : ℕ) : N.choose 2≤N^2 := by
  rw [← forwardPair_card]
  have he := Nat.card_le_card_of_injective (fun a : ForwardPair N => a.val) Subtype.val_injective
  simpa [Nat.card_prod,Nat.card_fin,pow_two] using he

theorem row_type_count_exact (L : ℕ) :
    Nat.card (RowType L G)=Fintype.card G*L.choose 2 := by
  let e : RowType L G ≃ ForwardPair L × G :=
    ⟨fun a => (⟨(a.val.1,a.val.2.1),a.property⟩,a.val.2.2),
      fun a => ⟨(a.1.val.1,a.1.val.2,a.2),a.1.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_prod,forwardPair_card,Nat.card_eq_fintype_card,mul_comm]

/-- Explicit polynomials in the group size and the probability
parameter bound the target size. The reserve carries the entire
dependence of the marker part before width amplification. -/
def reserveCoefficient (q λ : ℕ) : ℕ :=
  let P := 2*(q+1)
  let R := 4*(q+2)+2*λ+2
  let D := q*P^2
  let U := 16*R+2
  R*q*(P+D*P*4*U)

def pointCoefficient (q λ : ℕ) : ℕ :=
  let C := reserveCoefficient q λ
  2*(16+4*(C+13))*C

theorem uniform_reserve_bound {N λ d : ℕ} (hN : 2≤N)
    (P : UniformTrialParameters (Fintype.card G) N λ)
    (coord : RowType P.rows G ≃ Fin d) :
    P.reserve d≤reserveCoefficient (Fintype.card G) λ*N^13 := by
  let q := Fintype.card G
  let pC := 2*(q+1)
  let rC := 4*(q+2)+2*λ+2
  let dC := q*pC^2
  let uC := 16*rC+2
  let M := N.choose 2
  have hn : 1≤N := by omega
  have hSq : 1≤N^2 := by positivity
  have hN2 : N≤N^2 := by nlinarith
  have hM : M≤N^2 := forwardPair_card_bound N
  have hPrime : P.p≤pC*N := by
    have hQ : q≤(q+1)*N := by nlinarith
    have hNr : N≤(q+1)*N := by nlinarith
    exact P.prime_upper.trans (Nat.mul_le_mul_left _ (max_le hNr hQ))
  have hL : P.rows≤pC*N := (Nat.sub_le _ _).trans hPrime
  have hH : N*(q+1)^M≤2^(N+(q+1)*M) := calc
    _ ≤ 2^N*(2^(q+1))^M := Nat.mul_le_mul (le_two_power N)
      (Nat.pow_le_pow_left (le_two_power (q+1)) M)
    _ = _ := by rw [← pow_mul,← pow_add]
  have hh : P.h≤N+(q+1)*M := by
    by_contra hn
    have hBad := P.order_minimal (N+(q+1)*M) (by omega)
    exact (Nat.not_lt_of_ge hH) hBad
  have hh' : P.h≤(q+2)*N^2 := calc
    _ ≤ N+(q+1)*M := hh
    _ ≤ N^2+(q+1)*N^2 := Nat.add_le_add hN2 (Nat.mul_le_mul_left _ hM)
    _ = _ := by ring
  have hr : P.r+1≤rC*N^2 := calc
    _ ≤ 2*(2*P.h+λ+1) := P.trial_upper
    _ ≤ 2*(2*((q+2)*N^2)+λ*N^2+N^2) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ hh') (by nlinarith)) hSq)
    _ = _ := by dsimp [rC]; ring
  have hr' : P.r≤rC*N^2 := (Nat.le_succ _).trans hr
  have hd : d≤dC*N^2 := by
    have hCnt : d=q*P.rows.choose 2 := by
      rw [← Nat.card_fin d,← Nat.card_congr coord]
      exact row_type_count_exact _
    calc
      d = q*P.rows.choose 2 := hCnt
      _ ≤ q*(pC*N)^2 := Nat.mul_le_mul_left _
        ((forwardPair_card_bound _).trans (Nat.pow_le_pow_left hL _))
      _ = _ := by dsimp [dC]; ring
  have hS : P.grid≤4*N^2 := P.grid_upper.trans (Nat.mul_le_mul_left _ hM)
  have h₀ : P.radix₀≤4*N^2 := by
    have := P.first_radix_upper
    change P.radix₀≤2*(M+1) at this
    omega
  have h₁ : P.radix₁≤uC*N^6 := calc
    _ ≤ 2*(M*(2*P.r*P.grid-1)+1) := P.second_radix_upper
    _ ≤ 2*(N^2*(2*(rC*N^2)*(4*N^2))+N^6) := by
      have hW : 2*P.r*P.grid-1≤2*(rC*N^2)*(4*N^2) :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr') hS)
      have hOne : 1≤N^6 := by positivity
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hM hW) hOne)
    _ = _ := by dsimp [uC]; ring
  have hLg : N≤N^11 := by
    simpa using (Nat.pow_le_pow_right (show 0<N by omega) (show 1≤11 by decide))
  have hInner : P.rows+d*P.p*(P.radix₀*P.radix₁)≤(pC+dC*pC*4*uC)*N^11 := calc
    _ ≤ pC*N^11+(dC*N^2)*(pC*N)*((4*N^2)*(uC*N^6)) :=
      Nat.add_le_add (hL.trans (Nat.mul_le_mul_left _ hLg))
        (Nat.mul_le_mul (Nat.mul_le_mul hd hPrime) (Nat.mul_le_mul h₀ h₁))
    _ = _ := by ring
  calc
    P.reserve d ≤ (rC*N^2)*q*((pC+dC*pC*4*uC)*N^11) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right q hr) hInner
    _ = _ := by dsimp [reserveCoefficient,pC,rC,dC,uC,q]; ring

theorem uniform_point_bound {N λ d k b : ℕ} (hN : 2≤N)
    (P : UniformTrialParameters (Fintype.card G) N λ)
    (coord : RowType P.rows G ≃ Fin d)
    (hK : ∀ l<k, 2^l<P.reserve d)
    (hB : 2^b≤2*max 16 (max (16*N^2) (max (4*N*k) (12*N.choose 2)))) :
    2^b*P.reserve d≤pointCoefficient (Fintype.card G) λ*N^15 := by
  let C := reserveCoefficient (Fintype.card G) λ
  let W := 16+4*(C+13)
  have hRes : P.reserve d≤C*N^13 := uniform_reserve_bound hN P coord
  have hExp : C*N^13≤2^(C+13*N) := calc
    _ ≤ 2^C*(2^N)^13 := Nat.mul_le_mul (le_two_power C)
      (Nat.pow_le_pow_left (le_two_power N) _)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega
  have hk : k≤C+13*N := by
    by_contra hn
    exact (Nat.not_lt_of_ge (hRes.trans hExp)) (hK (C+13*N) (by omega))
  have hk' : k≤(C+13)*N := by
    have hc : C≤C*N := by nlinarith
    nlinarith
  have hM := forwardPair_card_bound N
  have hWidth : max 16 (max (16*N^2) (max (4*N*k) (12*N.choose 2)))≤W*N^2 := by
    have hw : 16≤W := by dsimp [W]; omega
    have h16 : 16*N^2≤W*N^2 := Nat.mul_le_mul_right _ hw
    refine max_le (?_ : 16≤W*N^2) (max_le h16 (max_le ?_ ?_))
    · exact (by nlinarith : 16≤16*N^2).trans h16
    · calc
        _ ≤ 4*N*((C+13)*N) := Nat.mul_le_mul_left _ hk'
        _ = (4*(C+13))*N^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [W]; omega)
    · exact (Nat.mul_le_mul_left _ hM).trans
        (Nat.mul_le_mul_right _ (show 12≤W by omega))
  calc
    _ ≤ (2*(W*N^2))*(C*N^13) := Nat.mul_le_mul (hB.trans (Nat.mul_le_mul_left _ hWidth)) hRes
    _ = _ := by dsimp [pointCoefficient,W,C]; ring

theorem randomized_uniform_scalar_size (N λ : ℕ) (hN : 2≤N) :
    ∃ P : UniformTrialParameters (Fintype.card G) N λ, ∃ d : ℕ,
      ∃ v : (Fin P.r → Fin d → Fin P.grid) → Option (Fin P.r) → RowType P.rows G → ℕ,
        (∀ w, letI := markerOrder (trialMultiplicity (v w))
          Free (markerRightAction trialAction (trialMultiplicity (v w)) (trialMultiplicity_invariant (v w)))) ∧
        (∀ w, Nat.card (Marked (trialMultiplicity (v w)))≤pointCoefficient (Fintype.card G) λ*N^15) ∧
        2^λ*Nat.card {w : Fin P.r → Fin d → Fin P.grid // ¬ SeparatesRanked.{u} N (v w)} ≤
          (P.grid^d)^P.r := by
  obtain ⟨P,d,k,b,coord,v,hK,hB,hFree,hSize,hFail⟩ := randomized_uniform_scalar (G := G) N λ hN
  exact ⟨P,d,v,hFree,fun w => (hSize w).trans (uniform_point_bound hN P coord hK hB),hFail⟩

/-- Binary width of the scalar. With `k` the ceiling binary logarithm
of the point count, the integer fits in the stated number of bits. -/
theorem trialInteger_bits {V E J : Type*} [Fintype V] [Fintype E] [Fintype J] {L : ℕ}
    (D : GainDigraph V E G) (v : J → RowType L G → ℕ) (N M k : ℕ)
    (hV : Fintype.card V≤N) (hE : Fintype.card E≤M)
    (hX : Nat.card (Marked (trialMultiplicity v))≤2^k) :
    trialInteger D v<2^(1+N*k+M*Nat.card (Marked (trialMultiplicity v))) := by
  classical
  letI : Fintype (Marked (trialMultiplicity v)) := Fintype.ofFinite _
  letI : Fintype (V → Marked (trialMultiplicity v)) := Fintype.ofFinite _
  letI : DecidableLE (TrialBase J L G) := Classical.decRel _
  let X := Nat.card (Marked (trialMultiplicity v))
  let hv := trialMultiplicity_invariant v
  have hTerm (f : V → Marked (trialMultiplicity v)) :
      2^totalLength D trialAction hv f≤(2:ℕ)^(M*X) :=
    Nat.pow_le_pow_right (by decide) ((scalar_length_bound D trialAction hv f).trans
      (Nat.mul_le_mul_right _ hE))
  have hSum : trialInteger D v≤X^(Fintype.card V)*2^(M*X) := calc
    _ ≤ ∑ _f : V → Marked (trialMultiplicity v), (2:ℕ)^(M*X) :=
      Finset.sum_le_sum (fun f _ => hTerm f)
    _ = _ := by simp [X,Nat.card_eq_fintype_card,Fintype.card_fun]
  have hCount : X^(Fintype.card V)≤2^(N*k) := calc
    _ ≤ (2^k)^(Fintype.card V) := Nat.pow_le_pow_left hX _
    _ ≤ (2^k)^N := Nat.pow_le_pow_right (by positivity) hV
    _ = _ := by rw [← pow_mul,mul_comm k N]
  have hVal : trialInteger D v≤2^(N*k+M*X) := by
    exact hSum.trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ hCount)
  exact hVal.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

end Saf.Scalar
