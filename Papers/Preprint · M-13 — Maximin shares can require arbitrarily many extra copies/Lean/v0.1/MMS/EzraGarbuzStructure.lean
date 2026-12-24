import MMS.EzraGarbuzMass

open scoped BigOperators

namespace MMS.EG

variable {n k : ℕ}

theorem qualifying_full_division_weight (hk : 1≤k) (he : 2∣k)
    (B : Slot n k → Finset (Good n k)) (hB : FullDivision B)
    (S : Slot n k → Finset (Fin (2*k))) (hS : ∀ i, (S i).card=k)
    (hU : ∀ i, ∑ j ∈ S i, x j=U k)
    (hVal : ∀ i, 3*T k≤∑ g ∈ B i, value (S i) g) :
    ∀ i, (∑ g ∈ B i, weight g)=T k := by
  classical
  letI := goodFintype n k
  have hLower (i : Slot n k) : T k≤∑ g ∈ B i, weight g :=
    qualifying_weight_at_least hk he (S i) (hS i) (B i) (hVal i)
  have hSum : (∑ i : Slot n k, ∑ g ∈ B i, weight g) = ∑ _i : Slot n k, T k := by
    rw [full_division_total B hB weight,divider_total_weight (S (.inl false)) (hS _) (hU _)]
    simp [nsmul_eq_mul]
  intro i
  by_contra hn
  have hStrict := Finset.sum_lt_sum (s := (Finset.univ : Finset (Slot n k)))
    (fun j _ => hLower j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hLower i) (Ne.symm hn)⟩
  exact (ne_of_lt hStrict) hSum.symm

theorem heavy_goods {n k : ℕ} (hk : 1≤k) :
    T k<2*weight (Good.P : Good n k) ∧ T k<2*weight (Good.Q : Good n k) ∧
      (∀ j, T k<2*weight (Good.Z j : Good n k)) ∧
      (∀ j, T k<2*weight (Good.D j : Good n k)) := by
  have hkZ : 1≤(k:ℤ) := by exact_mod_cast hk
  have hLo : (0:ℤ)≤(k^2/2:ℕ) := by positivity
  have hHi : ((k^2/2:ℕ):ℤ)≤(k:ℤ)^2 := by exact_mod_cast Nat.div_le_self (k^2) 2
  have h³ : (k:ℤ)^2≤(k:ℤ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (k:ℤ)) (sub_nonneg.mpr hkZ)]
  have hPos : 0<(k:ℤ)^2 := by positivity
  simp [weight,T,H,U]
  nlinarith

theorem distinct_heavy_split (hk : 1≤k) (B : Finset (Good n k))
    (hW : (∑ g ∈ B, weight g)=T k) {a b : Good n k} (ha : a ∈ B) (hb : b ∈ B) (hab : a≠b)
    (haW : T k<2*weight a) (hbW : T k<2*weight b) : False := by
  have hSum : weight a+weight b≤∑ g ∈ B, weight g := by
    have hs : ({a,b} : Finset (Good n k)) ⊆ B := Finset.insert_subset_iff.mpr
      ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
    simpa [hab] using Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun g _ _ => (weight_positive hk g).le)
  omega

theorem equal_weight_of_subset (hk : 1≤k) {B C : Finset (Good n k)} (hs : B⊆C)
    (hW : (∑ g ∈ B, weight g)=∑ g ∈ C, weight g) : B=C := by
  by_contra hn
  have hProper : B ⊂ C := lt_of_le_of_ne hs hn
  have hStrict := Finset.sum_lt_sum_of_ssubset hProper (fun g _ _ => weight_positive hk g)
  exact (ne_of_lt hStrict) hW

/-- Deduction k on Q forces every positive Y correction of the
recipient to be used. The total Y weight then fills the bundle
exactly, so the bundle determines its recipient's label set. -/
theorem q_bundle_forced (hk : 1≤k) (S : Finset (Fin (2*k)))
    (hS : S.card=k) (hU : ∑ j ∈ S, x j=U k) (B : Finset (Good n k)) (hQ : Good.Q ∈ B)
    (hW : (∑ g ∈ B, weight g)=T k) (hVal : 3*T k≤∑ g ∈ B, value S g) :
    B=qBundle S := by
  classical
  have hZ (j : Fin (2*k)) : Good.Z j ∉ B := fun hj =>
    distinct_heavy_split hk B hW hQ hj (by decide)
      (heavy_goods hk).2.1 ((heavy_goods hk).2.2.1 j)
  have hNonNeg : 0≤∑ g ∈ B, correction S g := by
    simp_rw [value_eq_weight_correction] at hVal
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hW] at hVal
    omega
  let F := (B.erase Good.Q).filter (activeY S)
  have hBound : (∑ g ∈ B.erase Good.Q, correction S g)≤F.card := by
    have hLoc (g : Good n k) (hg : g ∈ B.erase Good.Q) :
        correction S g ≤ if activeY S g then 1 else 0 := by
      have hB := (Finset.mem_erase.mp hg).2
      cases g <;> simp_all [correction,activeY] <;> split_ifs <;> omega
    simpa [F,← Finset.sum_filter,nsmul_eq_mul] using Finset.sum_le_sum hLoc
  have hc := Finset.sum_erase_add B (correction S) hQ
  simp only [correction] at hc
  have hCard : k≤F.card := by
    have : (k:ℤ)≤F.card := by omega
    exact_mod_cast this
  have hSub : F⊆S.image (Good.Y : Fin (2*k) → Good n k) := by
    intro g hg
    have h := (Finset.mem_filter.mp hg).2
    cases g <;> simp_all [activeY]
  have hFull : F=S.image (Good.Y : Fin (2*k) → Good n k) :=
    Finset.eq_of_subset_of_card_le hSub (Finset.card_image_le.trans (hS.symm ▸ hCard))
  have hSubset : qBundle S⊆B := by
    unfold qBundle
    apply Finset.insert_subset_iff.mpr
    exact ⟨hQ,fun g hg => (Finset.mem_erase.mp ((Finset.mem_filter.mp (hFull.symm ▸ hg)).1)).2⟩
  have hExact : (∑ g ∈ (qBundle S : Finset (Good n k)), weight g)=T k := by
    have hY : (∑ j ∈ S, (H k-x j)) = (k:ℤ)*H k-U k := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hS,hU]
    rw [qBundle,Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ he => Good.Y.inj he)]
    simp [weight,hY]
    ring
  exact (equal_weight_of_subset hk hSubset (hExact.trans hW.symm)).symm

private theorem x_bounds {k : ℕ} (hk : 1≤k) (j : Fin (2*k)) :
    6*(k:ℤ)^2 ≤ x j ∧ x j<8*(k:ℤ)^2 := by
  have hJ : (j.val:ℤ)<2*k := by exact_mod_cast j.isLt
  have hK : 0<(k:ℤ) := by exact_mod_cast hk
  have hj : 0≤(j.val:ℤ) := by positivity
  exact ⟨by unfold x; nlinarith [mul_nonneg hK.le hj],
    by unfold x; nlinarith [mul_pos hK (sub_pos.mpr hJ)]⟩

/-- A weight-T bundle with Z and X_j has exactly the residual
weight H−x_j after those two goods. It must use the matching Y_j. -/
theorem z_bundle_forces_partner (hk : 1≤k) (B : Finset (Good n k)) (i j : Fin (2*k))
    (hZ : Good.Z i ∈ B) (hX : Good.X j ∈ B) (hW : (∑ g ∈ B, weight g)=T k) :
    Good.Y j ∈ B := by
  classical
  let C := (B.erase (Good.Z i)).erase (Good.X j)
  have hX' : Good.X j ∈ B.erase (Good.Z i) := Finset.mem_erase.mpr ⟨by decide,hX⟩
  have hC : (∑ g ∈ C, weight g)=H k-x j := by
    have h₁ := Finset.sum_erase_add B weight hZ
    have h₂ := Finset.sum_erase_add (B.erase (Good.Z i)) weight hX'
    change (∑ g ∈ C, weight g)+weight (Good.X j : Good n k)=_ at h₂
    simp [weight] at h₁ h₂
    omega
  obtain ⟨hxL,hxU⟩ := x_bounds hk j
  have hPos : 0<(k:ℤ)^2 := by positivity
  have hBand : 0<H k-x j ∧ H k-x j≤11*(k:ℤ)^2 := by unfold H; constructor <;> nlinarith
  have hSmall (g : Good n k) (hg : g ∈ C) : ∃ l, g=Good.X l ∨ g=Good.Y l := by
    have hB := (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).2
    have hNe := (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).1
    have hLe : weight g≤∑ x ∈ C, weight x :=
      Finset.single_le_sum (fun h _ => (weight_positive hk h).le) hg
    rcases g with _|_|l|l|l|l|l
    · exact (distinct_heavy_split hk B hW hB hZ (by decide) (heavy_goods hk).1
        ((heavy_goods hk).2.2.1 i)).elim
    · exact (distinct_heavy_split hk B hW hB hZ (by decide) (heavy_goods hk).2.1
        ((heavy_goods hk).2.2.1 i)).elim
    · exact ⟨l,Or.inl rfl⟩
    · exact ⟨l,Or.inr rfl⟩
    · exact (distinct_heavy_split hk B hW hB hZ hNe ((heavy_goods hk).2.2.1 l)
        ((heavy_goods hk).2.2.1 i)).elim
    · simp [hC,weight,H] at hLe hxL
      nlinarith
    · exact (distinct_heavy_split hk B hW hB hZ (by decide) ((heavy_goods hk).2.2.2 l)
        ((heavy_goods hk).2.2.1 i)).elim
  have hLower (g : Good n k) (hg : g ∈ C) : 6*(k:ℤ)^2 ≤ weight g := by
    obtain ⟨l,rfl | rfl⟩ := hSmall g hg
    · exact (x_bounds hk l).1
    · have h := (x_bounds hk l).2
      simp [weight,H]
      nlinarith
  have hCcard : C.card=1 := by
    have hSum := Finset.sum_le_sum (s := C) hLower
    rw [hC,Finset.sum_const,nsmul_eq_mul] at hSum
    have hLt : C.card<2 := by
      by_contra h
      have hNat : (2:ℤ)≤C.card := by exact_mod_cast (show 2≤C.card by omega)
      have hm := mul_le_mul_of_nonneg_right hNat (by positivity : 0≤6*(k:ℤ)^2)
      linarith [hBand.2]
    have hNonempty : C.card≠0 := by
      intro h
      have he := Finset.card_eq_zero.mp h
      rw [he,Finset.sum_empty] at hC
      omega
    omega
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hCcard
  have hm : g ∈ C := hg.symm ▸ Finset.mem_singleton_self g
  obtain ⟨l,hl|hl⟩ := hSmall g hm
  · rw [hg,Finset.sum_singleton,hl] at hC
    have h := (x_bounds hk l).2
    simp [weight,H] at hC
    nlinarith
  · rw [hg,Finset.sum_singleton,hl] at hC
    simp [weight] at hC
    have hEq : x l=x j := by omega
    have hK : (k:ℤ)≠0 := by exact_mod_cast (show k≠0 by omega)
    unfold x at hEq
    have he := mul_left_cancel₀ hK hEq
    have hL : l=j := Fin.ext (by exact_mod_cast (show (l.val:ℤ)=j.val by omega))
    subst l
    exact hl ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2

end MMS.EG
