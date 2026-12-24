import MMS.EzraGarbuzShare

open scoped BigOperators

namespace MMS.EG

def weight {n k : ℕ} : Good n k → ℤ
  | .P => T k-U k
  | .Q => T k-k*H k+U k
  | .X j => x j
  | .Y j => H k-x j
  | .Z _ => T k-H k
  | .G _ => H k
  | .D _ => T k

def correction {n k : ℕ} (S : Finset (Fin (2*k))) : Good n k → ℤ
  | .Q => -k
  | .X j => if j∈S then 0 else -1
  | .Y j => if j∈S then 1 else 0
  | .Z _ => 1
  | .G _ => -1
  | _ => 0

theorem value_eq_weight_correction {n k : ℕ} (S : Finset (Fin (2*k))) (g : Good n k) :
    value S g = 3*weight g+correction S g := by
  cases g <;> simp [value,weight,correction] <;> split_ifs <;> ring

theorem weight_positive {n k : ℕ} (hk : 1≤k) (g : Good n k) : 0 < weight g := by
  have hkZ : 1≤(k:ℤ) := by exact_mod_cast hk
  have hd₀ : (0:ℤ)≤(k^2/2:ℕ) := by positivity
  have hd₁ : ((k^2/2:ℕ):ℤ) ≤ (k:ℤ)^2 := by exact_mod_cast Nat.div_le_self (k^2) 2
  have h₂ : 0<(k:ℤ)^2 := by positivity
  have h₃ : (k:ℤ)^2≤(k:ℤ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (k:ℤ)) (sub_nonneg.mpr hkZ)]
  cases g with
  | X j =>
    have hJ : (0:ℤ)≤j.val := by positivity
    exact mul_pos (by omega) (by dsimp [x]; omega)
  | Y j =>
    have hj : (j.val:ℤ) ≤ 2*k := by exact_mod_cast j.isLt.le
    have hMul := mul_le_mul_of_nonneg_left hj (by omega : (0:ℤ)≤k)
    simp [weight,H,x]
    nlinarith
  | _ => simp [weight,T,H,U] <;> nlinarith

private theorem U_weight_lattice (k : ℕ) (he : 2∣k) : (k:ℤ) ∣ U k := by
  have h : k^2/2=k*(k/2) := by rw [pow_two,Nat.mul_div_assoc k he]
  refine ⟨7*(k:ℤ)^2-(k/2:ℕ),?_⟩
  unfold U
  rw [h,Nat.cast_mul]
  ring

theorem weight_lattice {n k : ℕ} (he : 2∣k) (g : Good n k) : (k:ℤ) ∣ weight g := by
  have hH : (k:ℤ) ∣ H k := ⟨17*(k:ℤ),by unfold H; ring⟩
  have hT : (k:ℤ) ∣ T k := ⟨4*H k,by unfold T; ring⟩
  have hU := U_weight_lattice k he
  cases g with
  | P => exact dvd_sub hT hU
  | Q => exact dvd_add (dvd_sub hT (dvd_mul_right _ _)) hU
  | X j => exact dvd_mul_right _ _
  | Y j => exact dvd_sub hH (dvd_mul_right _ _)
  | Z j => exact dvd_sub hT hH
  | G _ => exact hH
  | D _ => exact hT

def zGood {n k : ℕ} : Good n k → Bool
  | .Z _ => true
  | _ => false

def activeY {n k : ℕ} (S : Finset (Fin (2*k))) : Good n k → Bool
  | .Y j => decide (j∈S)
  | _ => false

private theorem activeY_card_bound {n k : ℕ} (S : Finset (Fin (2*k))) (B : Finset (Good n k)) :
    (B.filter (activeY S)).card≤S.card := by
  have he : (B.filter (activeY S)) ⊆ S.image (Good.Y : Fin (2*k) → Good n k) := by
    intro g hg
    have h := (Finset.mem_filter.mp hg).2
    cases g <;> simp_all [activeY]
  exact (Finset.card_le_card he).trans Finset.card_image_le

theorem low_bundle_z_cap {n k : ℕ} (hk : 1≤k) (B : Finset (Good n k))
    (hW : (∑ x ∈ B, weight x)≤T k) : (B.filter zGood).card≤1 := by
  have hHalf : T k<2*(T k-H k) := by
    have hH : 0<H k := by unfold H; positivity
    have hkZ : 1≤(k:ℤ) := by exact_mod_cast hk
    unfold T
    nlinarith
  have hZ : (∑ g ∈ B.filter zGood, weight g) =
      ((B.filter zGood).card:ℤ)*(T k-H k) := by
    calc
      _ = ∑ _g ∈ B.filter zGood, T k-H k := Finset.sum_congr rfl (fun g hg => by
        have h := (Finset.mem_filter.mp hg).2
        cases g <;> simp_all [zGood,weight])
      _ = _ := by simp [nsmul_eq_mul]
  have hLe := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset zGood B)
    (fun g _ _ => (weight_positive hk g).le)
  rw [hZ] at hLe
  by_contra h
  have hNz : (2:ℤ)≤(B.filter zGood).card := by exact_mod_cast (show 2≤(B.filter zGood).card by omega)
  have hM := mul_le_mul_of_nonneg_right hNz (show 0≤T k-H k by omega)
  omega

theorem correction_cap {n k : ℕ} (S : Finset (Fin (2*k))) (B : Finset (Good n k)) :
    (∑ g ∈ B, correction S g) ≤ (S.card:ℤ)+(B.filter zGood).card := by
  have hLocal (g : Good n k) :
      correction S g ≤ (if activeY S g then 1 else 0)+(if zGood g then 1 else 0) := by
    cases g <;> simp [correction,activeY,zGood] <;> split_ifs <;> omega
  have h := Finset.sum_le_sum (s := B) (fun g _ => hLocal g)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter] at h
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_ofNat] at h
  have hCount : ((B.filter (activeY S)).card:ℤ) ≤ S.card := by
    exact_mod_cast activeY_card_bound S B
  omega

/-- The positive correction cannot bridge a deficit in the common
weight lattice. In a low-weight bundle there is at most one Z good,
so its correction is at most k+1, smaller than 3k. -/
theorem qualifying_weight_at_least {n k : ℕ} (hk : 1≤k) (he : 2∣k)
    (S : Finset (Fin (2*k))) (hS : S.card=k) (B : Finset (Good n k))
    (hv : 3*T k≤∑ x ∈ B, value S x) : T k≤∑ x ∈ B, weight x := by
  by_contra hn
  have hW : (∑ x ∈ B, weight x)<T k := lt_of_not_ge hn
  have hL : (k:ℤ) ∣ ∑ x ∈ B, weight x := Finset.dvd_sum (fun g _ => weight_lattice he g)
  have hT : (k:ℤ) ∣ T k := ⟨4*H k,by unfold T; ring⟩
  obtain ⟨d,hd⟩ := dvd_sub hT hL
  have hkZ : 0<(k:ℤ) := by exact_mod_cast hk
  have hD : 0<d := by
    by_contra h
    have hP := mul_nonpos_of_nonneg_of_nonpos hkZ.le (show d≤0 by omega)
    omega
  have hGap : (k:ℤ)≤T k-∑ x ∈ B, weight x := by
    rw [hd]
    simpa using mul_le_mul_of_nonneg_left (show (1:ℤ)≤d by omega) hkZ.le
  have hCorr := correction_cap S B
  have hz : ((B.filter zGood).card:ℤ)≤1 := by exact_mod_cast low_bundle_z_cap hk B hW.le
  rw [hS] at hCorr
  simp_rw [value_eq_weight_correction] at hv
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hv
  omega

/-- The divider's actual partition supplies exactly n units of
the common weight. The classification can therefore use equality
of weights in every qualifying allocation. -/
theorem divider_total_weight {n k : ℕ} (S : Finset (Fin (2*k)))
    (hS : S.card=k) (hU : ∑ j ∈ S, x j=U k) :
    letI := goodFintype n k
    (∑ g : Good n k, weight g) = (Fintype.card (Slot n k):ℤ)*T k := by
  classical
  letI := goodFintype n k
  let e : {j : Fin (2*k) // j∈S} ≃ Fin k := Fintype.equivOfCardEq (by simp [hS])
  have hB : FullDivision (bundles e) := ⟨fun i j hne => Finset.disjoint_left.mpr (fun g hi hj =>
    hne (((mem_bundles e i g).mp hi).symm.trans ((mem_bundles e j g).mp hj))),
    fun g => ⟨owner e g,(mem_bundles e _ _).mpr rfl⟩⟩
  have hExact (i : Slot n k) : ∑ g ∈ bundles e i, weight g = T k := by
    rcases i with (i | (j | d))
    · cases i
      · simp [bundles,pBundle,Finset.sum_insert,Finset.sum_image,weight,hU]
      · have h : ∑ j ∈ S, (H k-x j) = (k:ℤ)*H k-U k := by
          rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hS,hU]
        simp [bundles,qBundle,Finset.sum_insert,Finset.sum_image,weight,h]
    · by_cases hj : j∈S <;> simp [bundles,hj,Finset.sum_insert,weight] <;> ring
    · simp [bundles,weight]
  rw [← full_division_total (bundles e) hB weight]
  simp [hExact,nsmul_eq_mul]

end MMS.EG
