import Saf.UniformScalar
import Mathlib.NumberTheory.Bertrand

namespace Saf.Scalar

universe u
variable {G : Type*} [Group G] [Fintype G]

structure UniformTrialParameters (q N λ : ℕ) where
  p : ℕ
  prime : p.Prime
  prime_lower : max N q<p
  prime_upper : p≤2*max N q
  h : ℕ
  order_bound : N*(q+1)^(N.choose 2)≤2^h
  order_minimal : ∀ k<h, 2^k<N*(q+1)^(N.choose 2)
  t : ℕ
  r : ℕ
  trial_power : r+1=2^t
  trial_pos : 0<r
  trial_degree : N.choose 2≤r
  trial_slack : 2^λ*(N*(q+1)^(N.choose 2))^2≤2^r
  trial_upper : r+1≤2*(2*h+λ+1)
  trial_minimal : ∀ k<t, 2^k≤2*h+λ
  s : ℕ
  a : ℕ
  b : ℕ
  grid_lower : 2*N.choose 2≤2^s
  grid_upper : 2^s≤4*N.choose 2
  first_radix : N.choose 2<2^a
  first_radix_upper : 2^a≤2*(N.choose 2+1)
  second_radix : N.choose 2*(2*r*2^s-1)<2^b
  second_radix_upper : 2^b≤2*(N.choose 2*(2*r*2^s-1)+1)

/-- Choose the prime, trial count and radices simultaneously
using the same upper bound on the numbered input family. -/
theorem uniform_trial_parameters (q N λ : ℕ) (hq : 0<q) (hN : 2≤N) :
    Nonempty (UniformTrialParameters q N λ) := by
  let M := N.choose 2
  let H := N*(q+1)^M
  have hM : 0<M := Nat.choose_pos hN
  have hH : 0<H := by dsimp [H]; positivity
  obtain ⟨p,hPrime,hPL,hPU⟩ := Nat.exists_prime_lt_and_le_two_mul
    (show 1<max N q by have := le_max_left N q; omega)
  obtain ⟨h,hOrder,_,hMin⟩ := least_power_two H hH
  obtain ⟨t,r,hPow,hR,hSlack,hUpper,hTrialMin⟩ := choose_trial_count H λ h hOrder
  have hPowM : 2^M≤2^h := calc
    _ ≤ (q+1)^M := Nat.pow_le_pow_left (by omega) _
    _ ≤ H := by dsimp [H]; nlinarith [Nat.zero_le ((q+1)^M)]
    _ ≤ _ := hOrder
  have hMh : M≤h := by
    by_contra hn
    have hBad : (2:ℕ)^h<2^M := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hMr : M≤r := by omega
  have hRpos : 0<r := hM.trans_le hMr
  obtain ⟨s,a,b,hGrid,hGridUp,_,hA,hAU,_,hB,hBU,_⟩ := choose_trial_radices M r hM hRpos
  exact ⟨⟨p,hPrime,hPL,hPU,h,hOrder,hMin,t,r,hPow,hRpos,hMr,hSlack,
    hPow.symm ▸ hUpper,hTrialMin,s,a,b,hGrid,hGridUp,hA,hAU,hB,hBU⟩⟩

namespace UniformTrialParameters

variable {q N λ : ℕ}

abbrev rows (P : UniformTrialParameters q N λ) := P.p-1
abbrev grid (P : UniformTrialParameters q N λ) := 2^P.s
abbrev radix₀ (P : UniformTrialParameters q N λ) := 2^P.a
abbrev radix₁ (P : UniformTrialParameters q N λ) := 2^P.b

def reserve (P : UniformTrialParameters q N λ) (d : ℕ) : ℕ :=
  (P.r+1)*q*(P.rows+d*P.p*(P.radix₀*P.radix₁))

theorem reserve_pos (P : UniformTrialParameters q N λ) (hN : 2≤N) (hq : 0<q) (d : ℕ) :
    0<P.reserve d := by
  have hp := (le_max_left N q).trans_lt P.prime_lower
  have hL : 0<P.rows := by change 0<P.p-1; omega
  unfold reserve
  positivity

theorem prime_coprime_radices (P : UniformTrialParameters q N λ) (hN : 2≤N) (b : ℕ) :
    P.p.Coprime (2^b*(P.radix₀*P.radix₁)) := by
  have hp : 2<P.p := hN.trans_lt ((le_max_left N q).trans_lt P.prime_lower)
  apply P.prime.coprime_iff_not_dvd.mpr
  change ¬ P.p∣2^b*(2^P.a*2^P.b)
  rw [← pow_add,← pow_add]
  exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hp) (P.prime.dvd_of_dvd_pow h)

end UniformTrialParameters

/-- Prescribe all anchor residues for every trial sample with one
width and size reserve. The bound counts every marked point. -/
theorem uniform_trial_markers (N λ : ℕ) (hN : 2≤N)
    (P : UniformTrialParameters (Fintype.card G) N λ)
    (coord : RowType P.rows G ≃ Fin d) :
    ∃ k b : ℕ,
      (∀ l<k, 2^l<P.reserve d) ∧
      2^b≤2*max 16 (max (16*N^2) (max (4*N*k) (12*N.choose 2))) ∧
      3*N.choose 2<2^b ∧ 1≤2^b*P.reserve d ∧
      (2^b*P.reserve d)^N*2^(3*N.choose 2)<2^(2^b) ∧
      ∃ v : (Fin P.r → Fin d → Fin P.grid) → Option (Fin P.r) → RowType P.rows G → ℕ,
        (∀ w j s, P.p∣v w j s) ∧
        (∀ w, Nat.card (Marked (trialMultiplicity (v w)))≤2^b*P.reserve d) ∧
        (∀ w (a : Anchors (TrialBase (Option (Fin P.r)) P.rows G)),
          (markedIntervalCount (v := trialMultiplicity (v w)) (.inl a.val.1) (.inl a.val.2) :
            ZMod (2^b*(P.radix₀*P.radix₁))) =
            (2^b:ZMod (2^b*(P.radix₀*P.radix₁)))*
              (1+P.radix₀*trialWeight (sampledWeights coord w) a)) := by
  classical
  have hq : 0<Fintype.card G := Fintype.card_pos
  let T := P.reserve d
  have hT : 0<T := P.reserve_pos hN hq d
  obtain ⟨k,hK,_,hKM⟩ := least_power_two T hT
  obtain ⟨b,_,hB,hWidth,hBU⟩ := choose_scalar_width N (N.choose 2) T k hK
  let B := (2:ℕ)^b
  have hBpos : 0<B := by positivity
  have hBT : 1≤B*T := by positivity
  have hd : rowTypeCount P.rows G=d := by
    rw [rowTypeCount,Nat.card_congr coord,Nat.card_fin]
  have hInput (w : Fin P.r → Fin d → Fin P.grid) :=
    trial_target_markers P.p B P.radix₀ P.radix₁ P.prime.pos hBpos
      (by positivity) (by positivity) (P.prime_coprime_radices hN b) (sampledWeights coord w)
  choose v hDiv _ hCode hSize _ using hInput
  refine ⟨k,b,hKM,hBU,hB,hBT,hWidth,v,hDiv,?_ ,hCode⟩
  intro w
  simpa [B,T,UniformTrialParameters.reserve,hd] using hSize w

/-- A family of actual marked free targets with a single size
reserve. At most a 2⁻λ fraction of the samples fail to distinguish
all supported ranked digraphs by their original positive scalars. -/
theorem randomized_uniform_scalar (N λ : ℕ) (hN : 2≤N) :
    ∃ P : UniformTrialParameters (Fintype.card G) N λ,
      ∃ d k b : ℕ, ∃ coord : RowType P.rows G ≃ Fin d,
      ∃ v : (Fin P.r → Fin d → Fin P.grid) → Option (Fin P.r) → RowType P.rows G → ℕ,
        (∀ l<k, 2^l<P.reserve d) ∧
        2^b≤2*max 16 (max (16*N^2) (max (4*N*k) (12*N.choose 2))) ∧
        (∀ w, letI := markerOrder (trialMultiplicity (v w))
          Free (markerRightAction trialAction (trialMultiplicity (v w)) (trialMultiplicity_invariant (v w)))) ∧
        (∀ w, Nat.card (Marked (trialMultiplicity (v w)))≤2^b*P.reserve d) ∧
        2^λ*Nat.card {w : Fin P.r → Fin d → Fin P.grid // ¬ SeparatesRanked.{u} N (v w)} ≤
          (P.grid^d)^P.r := by
  classical
  obtain ⟨P⟩ := uniform_trial_parameters (Fintype.card G) N λ Fintype.card_pos hN
  letI : Fact P.p.Prime := ⟨P.prime⟩
  letI : Fintype (RowType P.rows G) := Fintype.ofFinite _
  let d := Fintype.card (RowType P.rows G)
  let coord : RowType P.rows G ≃ Fin d := Fintype.equivFin _
  obtain ⟨k,b,hKM,hBU,hB,hBT,hWidth,v,hDiv,hSize,hCode⟩ := uniform_trial_markers N λ hN P coord
  refine ⟨P,d,k,b,coord,v,hKM,hBU,fun w => trial_marked_free (v w),hSize,?_⟩
  have hN' : N<P.p := (le_max_left _ _).trans_lt P.prime_lower
  have hp : 2<P.p := hN.trans_lt hN'
  have hG : Fintype.card G<P.p := (le_max_right _ _).trans_lt P.prime_lower
  have hS : 0<P.grid := by positivity
  let BadProduct (w : Fin P.r → Fin d → Fin P.grid) : Prop :=
    ∃ A B : NumberedPresentation N G, ¬ A.componentList.Perm B.componentList ∧
      A.trialProductFor coord P.r hS w=B.trialProductFor coord P.r hS w
  have hRecover (w : Fin P.r → Fin d → Fin P.grid) (hw : ¬ BadProduct w) :
      SeparatesRanked.{u} N (v w) := by
    apply separatesRanked_of_numbered (v w) (trial_target_two (by change 2≤P.p-1; omega) (v w))
    intro A B he
    apply (numbered_switching_from_products coord hS P.trial_pos w P.t (2^b)
      P.radix₀ P.radix₁ (P.reserve d) P.trial_power hN' hp hG P.first_radix P.second_radix
      hB hBT hWidth (v w) (hDiv w) (hSize w) (hCode w) ?_ A B).mp he
    intro C D he
    by_contra hf
    exact hw ⟨C,D,hf,he⟩
  have hMap : Nat.card {w // ¬ SeparatesRanked.{u} N (v w)}≤Nat.card {w // BadProduct w} := by
    apply Nat.card_le_card_of_injective
      (fun w => (⟨w.val,by by_contra h; exact w.property (hRecover w.val h)⟩ : {w // BadProduct w}))
    exact fun x y he => Subtype.ext (congrArg Subtype.val he)
  exact (Nat.mul_le_mul_left (2^λ) hMap).trans
    (numbered_trial_collisions coord P.r λ P.trial_pos hS hN' hG
      P.trial_degree P.grid_lower P.trial_slack)

/-- A single free marked target distinguishes all the supported
inputs. One positive unit of collision slack already guarantees
that at least one sample succeeds. -/
theorem uniform_scalar_target (N : ℕ) (hN : 2≤N) :
    ∃ L r : ℕ, ∃ v : Option (Fin r) → RowType L G → ℕ,
      (letI := markerOrder (trialMultiplicity v)
       Free (markerRightAction trialAction (trialMultiplicity v) (trialMultiplicity_invariant v))) ∧
      SeparatesRanked.{u} N v := by
  classical
  obtain ⟨P,d,_,b,coord,v,_,_,hFree,_,hBad⟩ := randomized_uniform_scalar (G := G) N 1 hN
  have hExists : ∃ w, SeparatesRanked.{u} N (v w) := by
    by_contra hn
    let e : (Fin P.r → Fin d → Fin P.grid) ≃ {w // ¬ SeparatesRanked.{u} N (v w)} :=
      ⟨fun w => ⟨w,fun hw => hn ⟨w,hw⟩⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    have hCount : Nat.card {w // ¬ SeparatesRanked.{u} N (v w)}=(P.grid^d)^P.r := by
      rw [← Nat.card_congr e,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,Nat.card_fin]
    have hPos : 0<(P.grid^d)^P.r := by positivity
    rw [hCount] at hBad
    omega
  obtain ⟨w,hw⟩ := hExists
  exact ⟨P.rows,P.r,v w,hFree w,hw⟩

end Saf.Scalar
