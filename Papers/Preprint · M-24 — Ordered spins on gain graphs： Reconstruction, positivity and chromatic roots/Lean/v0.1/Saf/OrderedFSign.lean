import Saf.OrderedFCore

open scoped BigOperators

namespace Saf.OrderedWitness

variable {Q : Type*} [Fintype Q] [PartialOrder Q] [Nonempty Q]

abbrev FQuadruple (Q : Type*) := Q × Q × Q × Q

noncomputable def tripleArmWeight (p q : Q → ℝ) (a : FQuadruple Q) : ℝ := by
  classical
  exact if a.1≤a.2.1 ∧ a.2.1≤a.2.2.1 then p a.1*q a.2.2.2 else 0

noncomputable def comparableArmWeight (p q : Q → ℝ) (a : FQuadruple Q) : ℝ := by
  classical
  exact if a.2.2.2≤a.2.2.1 then tripleArmWeight p q a else 0

noncomputable def armTotal (p q : Q → ℝ) : ℝ :=
  ∑ a : FQuadruple Q, tripleArmWeight p q a

noncomputable def armComparableTotal (p q : Q → ℝ) : ℝ :=
  ∑ a : FQuadruple Q, comparableArmWeight p q a

/-- The contribution in which both designated long-path edges
are omitted. The two compulsory short paths give identical
factors after summing the remaining optional long edges. -/
noncomputable def fOmittedTwoTerm (p q : Q → ℝ) (k : ℝ) : ℝ :=
  -(k^2)*∑ a : FQuadruple Q, ∑ b : FQuadruple Q,
    (comparableArmWeight p q a-k*tripleArmWeight p q a)*
    (comparableArmWeight p q b-k*tripleArmWeight p q b)

theorem fOmittedTwo_exact (p q : Q → ℝ) (k : ℝ) :
    fOmittedTwoTerm p q k=-(k^2)*(armComparableTotal p q-k*armTotal p q)^2 := by
  classical
  unfold fOmittedTwoTerm armComparableTotal armTotal
  simp only [← Finset.mul_sum,← Finset.sum_mul,Finset.sum_sub_distrib,sq]
  ring

theorem armTotal_ge_one (p q : Q → ℝ) (hp : ∀ x, 0≤p x) (hq : ∀ x, 0≤q x)
    (hP : ∃ x, p x=1) (hQ : ∃ y, q y=1) : 1≤armTotal p q := by
  classical
  obtain ⟨x,hx⟩ := hP
  obtain ⟨y,hy⟩ := hQ
  let a : FQuadruple Q := (x,x,x,y)
  have hNon (a : FQuadruple Q) : 0≤tripleArmWeight p q a := by
    unfold tripleArmWeight
    split
    · exact mul_nonneg (hp _) (hq _)
    · exact le_rfl
  have hs := Finset.single_le_sum (fun i (_ : i∈(Finset.univ : Finset (FQuadruple Q))) => hNon i)
    (Finset.mem_univ a)
  simpa [a,tripleArmWeight,hx,hy,armTotal] using hs

/-- At one of the manuscript's two test points the negative
square is bounded above by −ε⁴/(64s⁴). -/
theorem fOmittedTwo_test_points (p q : Q → ℝ)
    (hp : ∀ x, 0≤p x) (hq : ∀ x, 0≤q x)
    (hP : ∃ x, p x=1) (hQ : ∃ y, q y=1)
    (ε : ℝ) (hε : 0<ε) :
    ∃ z : ℝ, (z=ε/2 ∨ z=ε) ∧
      fOmittedTwoTerm p q (z/Fintype.card Q)≤-ε^4/(64*(Fintype.card Q:ℝ)^4) := by
  let s : ℝ := Fintype.card Q
  let A := armTotal p q
  let B := armComparableTotal p q
  let k₀ := ε/(2*s)
  let k₁ := ε/s
  let Δ := ε/(4*s)
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hA : 1≤A := armTotal_ge_one p q hp hq hP hQ
  have hGap : k₁-k₀=2*Δ := by dsimp [k₀,k₁,Δ]; field_simp; ring
  have hPick : Δ≤|k₀-B/A| ∨ Δ≤|k₁-B/A| := by
    by_contra hn
    have h := abs_sub (k₁-B/A) (k₀-B/A)
    rw [show k₁-B/A-(k₀-B/A)=k₁-k₀ by ring,hGap,
      abs_of_nonneg (by dsimp [Δ]; positivity)] at h
    push_neg at hn
    linarith
  have hBound (k : ℝ) (hk : k₀≤k) (hd : Δ≤|k-B/A|) :
      -(k^2)*(B-k*A)^2≤-ε^4/(64*s^4) := by
    have hA₀ : 0<A := by linarith
    have hAbs : |B-k*A|=A*|k-B/A| := by
      rw [show B-k*A=-(A*(k-B/A)) by field_simp; ring,abs_neg,abs_mul,abs_of_pos hA₀]
    have hDiff : Δ≤|B-k*A| := by
      rw [hAbs]
      exact (le_mul_of_one_le_left (abs_nonneg _) hA).trans
        (mul_le_mul_of_nonneg_left hd hA₀.le)
    have hK : 0≤k₀ := by dsimp [k₀]; positivity
    have hΔ : 0≤Δ := by dsimp [Δ]; positivity
    have hK2 := pow_le_pow_left₀ hK hk 2
    have hB2 : Δ^2≤(B-k*A)^2 := (pow_le_pow_left₀ hΔ hDiff 2).trans_eq (sq_abs _)
    have hProduct := mul_le_mul hK2 hB2 (by positivity : 0≤Δ^2) (sq_nonneg k)
    have hEq : k₀^2*Δ^2=ε^4/(64*s^4) := by
      dsimp [k₀,Δ]
      field_simp
      ring
    rw [hEq] at hProduct
    nlinarith
  rcases hPick with h|h
  · refine ⟨ε/2,Or.inl rfl,?_⟩
    rw [fOmittedTwo_exact,show ε/2/s=k₀ by dsimp [k₀]; field_simp; ring]
    exact hBound k₀ le_rfl h
  · refine ⟨ε,Or.inr rfl,?_⟩
    rw [fOmittedTwo_exact]
    have h01 : k₀≤k₁ := by rw [← sub_nonneg,hGap]; dsimp [Δ]; positivity
    exact hBound k₁ h01 h

/-- The uniform-root tolerance makes the upper bound for every
remaining selection smaller than the negative two-omission
contribution at its chosen test point. -/
theorem fUniform_error_dominated (r : ℕ) (ε : ℝ)
    (h : 8*(Fintype.card Q:ℝ)^3*(2/3:ℝ)^r<ε) :
    64*(Fintype.card Q:ℝ)^8*(4/9:ℝ)^(2*r)<
      ε^4/(64*(Fintype.card Q:ℝ)^4) := by
  let s : ℝ := Fintype.card Q
  have hs : 0<s := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hPow := pow_lt_pow_left₀ (show 0≤8*s^3*(2/3:ℝ)^r by positivity) h (by decide : 4≠0)
  apply (lt_div_iff₀ (by positivity : 0<64*s^4)).mpr
  have he : 64*s^8*(4/9:ℝ)^(2*r)*(64*s^4)=(8*s^3*(2/3:ℝ)^r)^4 := by
    rw [show (4/9:ℝ)=(2/3:ℝ)^2 by norm_num,← pow_mul,mul_pow,mul_pow,← pow_mul]
    have hk : 2*(2*r)=r*4 := by omega
    rw [hk]
    ring
  rw [he]
  exact hPow

end Saf.OrderedWitness
