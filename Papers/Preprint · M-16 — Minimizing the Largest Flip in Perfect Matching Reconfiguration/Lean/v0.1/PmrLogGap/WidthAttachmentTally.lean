import PmrLogGap.WidthAverages

open scoped BigOperators

namespace PmrLogGap.Width

variable {A I J : Type*} [Fintype I] [Fintype J] [DecidableEq A]

private noncomputable def uses (S : Finset A) (f : A → I) (i : I) : ℕ := by
  classical
  exact (S.filter (fun a => f a=i)).card

private theorem charge_by_returns (S : Finset A) (f : A → I) (s : I → ℕ) :
    (∑ a ∈ S, s (f a))=∑ i : I, uses S f i*s i := by
  classical
  calc
    _ = ∑ a ∈ S, ∑ i : I, if f a=i then s i else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      simp
    _ = ∑ i : I, ∑ a ∈ S, if f a=i then s i else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp [uses,nsmul_eq_mul]

private theorem charged_at_most_twice (S : Finset A) (f : A → I) (s : I → ℕ)
    (h : ∀ i, uses S f i≤2) :
    (∑ a ∈ S, s (f a))≤2*∑ i : I, s i := by
  rw [charge_by_returns,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (h i))

private theorem truncated_with_repeats (S : Finset A) (f : A → I) (s : I → ℕ)
    (h : ∀ i, uses S f i≤2) :
    (∑ a ∈ S, min 2 (s (f a)))≤
      (∑ i : I, s i)+2*(Finset.univ.filter (fun i => uses S f i=2)).card := by
  classical
  rw [charge_by_returns]
  calc
    _ ≤ ∑ i : I, (s i+if uses S f i=2 then 2 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : uses S f i=2
      · rw [hi,if_pos rfl]
        have h₁ : min 2 (s i)≤s i := min_le_right _ _
        have h₂ : min 2 (s i)≤2 := min_le_left _ _
        omega
      · have h₀ : uses S f i≤1 := by have := h i; omega
        rw [if_neg hi]
        exact (Nat.mul_le_mul_right _ h₀).trans (by simpa using min_le_right 2 (s i))
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp [nsmul_eq_mul,mul_comm]

/-- The two attachment counts. At each shared attachment the two
slacks total at least two. A distinct exclusive edge is charged
for each return that has two shared attachments. -/
theorem charge_shared_attachments
    (S : Finset A) (f : A → I) (g : A → J) (s : I → ℕ) (t : J → ℕ)
    (hF : ∀ i, uses S f i≤2) (hG : ∀ j, uses S g j≤2)
    (hSlack : ∀ a∈S, 2≤s (f a)+t (g a))
    (exclusive : ℕ)
    (hRepeat : (Finset.univ.filter (fun i => uses S f i=2)).card+
      (Finset.univ.filter (fun j => uses S g j=2)).card≤exclusive) :
    S.card≤(∑ i, s i)+(∑ j, t j) ∧
      2*S.card≤(∑ i, s i)+(∑ j, t j)+2*exclusive := by
  classical
  have hAtMost :=
    Nat.add_le_add (charged_at_most_twice S f s hF) (charged_at_most_twice S g t hG)
  have hLower : 2*S.card≤(∑ a ∈ S, s (f a))+(∑ a ∈ S, t (g a)) := by
    rw [← Finset.sum_add_distrib]
    simpa [nsmul_eq_mul,mul_comm] using Finset.sum_le_sum (s := S) (fun a ha => hSlack a ha)
  have hTrunc (a : A) (ha : a∈S) : 2≤min 2 (s (f a))+min 2 (t (g a)) := by
    have := hSlack a ha
    omega
  have hLower' : 2*S.card≤(∑ a ∈ S, min 2 (s (f a)))+(∑ a ∈ S, min 2 (t (g a))) := by
    rw [← Finset.sum_add_distrib]
    simpa [nsmul_eq_mul,mul_comm] using Finset.sum_le_sum (s := S) (fun a ha => hTrunc a ha)
  have hUpper' := Nat.add_le_add (truncated_with_repeats S f s hF) (truncated_with_repeats S g t hG)
  constructor <;> omega

/-- The manuscript's two slack bounds follow after reserving two
units for every common W edge and three for each whole common return.
S counts the remaining shared attachments. -/
theorem overlap_slack_of_attachments
    (S : Finset A) (f : A → I) (g : A → J) (s : I → ℕ) (t : J → ℕ)
    (hF : ∀ i, uses S f i≤2) (hG : ∀ j, uses S g j≤2) (hSlack : ∀ a∈S, 2≤s (f a)+t (g a))
    (D A m w e : ℕ) (hA : A=S.card+2*m)
    (hD : 2*w+3*m+(∑ i, s i)+(∑ j, t j)≤D)
    (hRepeat : (Finset.univ.filter (fun i => uses S f i=2)).card+
      (Finset.univ.filter (fun j => uses S g j=2)).card≤e) :
    2*w+A+m≤D ∧ 2*w+2*A≤D+m+2*e := by
  have h := charge_shared_attachments S f g s t hF hG hSlack e hRepeat
  omega

/-- The return displacement congruence has a unique short
representative. It identifies the minority count on either side
without needing a choice of orientation when the sum is zero. -/
theorem displacement_short_representative (k a b : ℕ) (d : ℤ) (hk : 0<k)
    (hd₁ : -(k:ℤ)<d) (hd₂ : d<k) (hSum : a+b=2*k)
    (hMod : d≡(a:ℤ) [ZMOD (2*k:ℕ)]) :
    (a<k ∧ d=a) ∨ (b<k ∧ d=-(b:ℤ)) := by
  have hK : (0:ℤ)<k := by exact_mod_cast hk
  have ha : (0:ℤ)≤a := by positivity
  have hb : (0:ℤ)≤b := by positivity
  have hAB : (a:ℤ)+(b:ℤ)=2*k := by exact_mod_cast hSum
  have h := Int.modEq_iff_dvd.mp hMod
  obtain ⟨q,hq⟩ := h
  push_cast at hq
  have hBounds : 0≤q ∧ q≤1 := by
    constructor
    · by_contra hn
      have hBad := mul_le_mul_of_nonneg_left (show q≤-1 by omega) (show 0≤(2:ℤ)*k by positivity)
      nlinarith
    · by_contra hn
      have hBad := mul_le_mul_of_nonneg_left (show 2≤q by omega) (show 0≤(2:ℤ)*k by positivity)
      nlinarith
  have hCases : q=0 ∨ q=1 := by omega
  rcases hCases with rfl|rfl
  · left
    simp only [mul_zero,sub_eq_zero] at hq
    exact ⟨by exact_mod_cast (hq ▸ hd₂),hq.symm⟩
  · right
    have hD : d=-(b:ℤ) := by nlinarith
    exact ⟨by exact_mod_cast (show (b:ℤ)<k by linarith),hD⟩

/-- The final numerical exceptional case of the sharp overlap
proof. If the loss is at most one, both matchings must use one
return, all minority edges must be common, and the returns have
no shared attachment. -/
theorem sharp_overlap_exception (r loss f m w u v e A D c : ℕ) (hr : 0<r)
    (hS : loss+c+A+(r-f)=3*r) (hfR : f≤r)
    (hA : A≤f+m) (h₁ : f+m+2*w≤loss)
    (h₂ : f+A+2*w≤loss+m+2*e) (hD : D+f≤loss+A)
    (hu : u≤f) (hv : v≤f) (hE : e+u+v=2*f)
    (hf0 : f=0 → loss=2*r)
    (hu₀ : u=0 → A=0 ∧ r≤D) (hv₀ : v=0 → A=0 ∧ r≤D)
    (hLoss : loss≤1) :
    loss=1 ∧ f=1 ∧ m=0 ∧ w=0 ∧ u=1 ∧ v=1 ∧ e=0 ∧ A=0 ∧ D=0 ∧ c=2*r := by
  have hf : 0<f := by
    by_contra hn
    have h := hf0 (by omega)
    omega
  have hu' : 0<u := by
    by_contra hn
    obtain ⟨_,_⟩ := hu₀ (by omega)
    omega
  have hv' : 0<v := by
    by_contra hn
    obtain ⟨_,_⟩ := hv₀ (by omega)
    omega
  omega

end PmrLogGap.Width
