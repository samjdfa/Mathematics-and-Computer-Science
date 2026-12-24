import RB_RandomBases.Proofs.Projection

/-! Complementary-minor and next-pivot tests in Section 2.1. -/
namespace BasisExchange.RB

section Complementary

variable {K U V X Y : Type} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

def trailing (L : U × V ≃ₗ[K] X × Y) : V →ₗ[K] Y :=
  (LinearMap.snd K X Y).comp (L.toLinearMap.comp (LinearMap.inr K U V))

def inverseLeading (L : U × V ≃ₗ[K] X × Y) : X →ₗ[K] U :=
  (LinearMap.fst K U V).comp (L.symm.toLinearMap.comp (LinearMap.inl K X Y))

theorem complementary_injective (L : U × V ≃ₗ[K] X × Y) :
    Function.Injective (trailing L) ↔ Function.Injective (inverseLeading L) := by
  simp only [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro hd x hx
    change (L.symm (x, 0)).1 = 0 at hx
    have hv : (0, (L.symm (x, 0)).2) = L.symm (x, 0) := Prod.ext hx.symm rfl
    have hzero : trailing L (L.symm (x, 0)).2 = 0 := by
      change (L (0, (L.symm (x, 0)).2)).2 = 0
      rw [hv, L.apply_symm_apply]
    have hu := hd _ hzero
    have hh := congrArg L hv
    rw [hu, L.map_zero, L.apply_symm_apply] at hh
    exact (congrArg Prod.fst hh).symm
  · intro hc v hv
    change (L (0, v)).2 = 0 at hv
    have hx : ((L (0, v)).1, 0) = L (0, v) := Prod.ext rfl hv.symm
    have hzero : inverseLeading L (L (0, v)).1 = 0 := by
      change (L.symm ((L (0, v)).1, 0)).1 = 0
      rw [hx, L.symm_apply_apply]
    have hx0 := hc _ hzero
    have hh := congrArg L.symm hx
    rw [hx0, L.symm.map_zero, L.symm_apply_apply] at hh
    exact (congrArg Prod.snd hh).symm

theorem complementary_surjective (L : U × V ≃ₗ[K] X × Y) :
    Function.Surjective (trailing L) ↔ Function.Surjective (inverseLeading L) := by
  constructor
  · intro hd u
    obtain ⟨v, hv⟩ := hd (L (u, 0)).2
    change (L (0, v)).2 = (L (u, 0)).2 at hv
    let p := L (u, 0) - L (0, v)
    have hp : (p.1, 0) = p := Prod.ext rfl (sub_eq_zero.mpr hv.symm).symm
    refine ⟨p.1, ?_⟩
    change (L.symm (p.1, 0)).1 = u
    rw [hp]
    simp [p, map_sub]
  · intro hc y
    obtain ⟨x, hx⟩ := hc (L.symm (0, y)).1
    change (L.symm (x, 0)).1 = (L.symm (0, y)).1 at hx
    let p := L.symm (0, y) - L.symm (x, 0)
    have hp : (0, p.2) = p := Prod.ext (sub_eq_zero.mpr hx.symm).symm rfl
    refine ⟨p.2, ?_⟩
    change (L (0, p.2)).2 = y
    rw [hp]
    simp [p, map_sub]

/-- Inverse-leading and original-trailing minors are simultaneously
invertible. Their individual sizes may be zero. -/
theorem complementary_bijective (L : U × V ≃ₗ[K] X × Y) :
    Function.Bijective (trailing L) ↔ Function.Bijective (inverseLeading L) :=
  and_congr (complementary_injective L) (complementary_surjective L)

end Complementary

section Enlargement

variable {K U X : Type} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X]

/-- The enlarged cut, adjoining one row and one column, after choosing
coordinates on the previously invertible leading block. -/
def enlarge (L : U ≃ₗ[K] X) (b : X) (c : U →ₗ[K] K) (d : K) :
    U × K →ₗ[K] X × K :=
  ((L.toLinearMap.comp (LinearMap.fst K U K)) +
    ((LinearMap.snd K U K).smulRight b)).prod
    ((c.comp (LinearMap.fst K U K)) + (LinearMap.snd K U K).smulRight d)

theorem enlarge_apply (L : U ≃ₗ[K] X) (b : X) (c : U →ₗ[K] K) (d : K) (u : U) (t : K) :
    enlarge L b c d (u, t) = (L u + t • b, c u + t * d) := rfl

/-- Eliminating the old columns leaves a single pivot. The enlarged
cut is invertible exactly when that residual entry is nonzero. -/
theorem enlarge_bijective_iff (L : U ≃ₗ[K] X) (b : X) (c : U →ₗ[K] K) (d : K) :
    Function.Bijective (enlarge L b c d) ↔ d - c (L.symm b) ≠ 0 := by
  let δ := d - c (L.symm b)
  constructor
  · intro hb hδ
    have he : enlarge L b c d (-L.symm b, 1) = 0 := by
      rw [enlarge_apply, map_neg, L.apply_symm_apply, one_smul, neg_add_cancel, map_neg, one_mul]
      apply Prod.ext rfl
      change -c (L.symm b) + d = 0
      simpa [sub_eq_add_neg, add_comm] using hδ
    have hh := hb.1 (he.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd hh)
  · intro hδ
    have hsolve (x : X) (y : K) :
        ∃ u t, enlarge L b c d (u,t) = (x,y) := by
      let t := (y - c (L.symm x)) / δ
      refine ⟨L.symm (x - t • b), t, ?_⟩
      rw [enlarge_apply, L.apply_symm_apply]
      apply Prod.ext
      · change x - t • b + t • b = x
        abel
      · change c (L.symm (x - t • b)) + t * d = y
        rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul]
        calc
          _ = c (L.symm x) + t * δ := by dsimp only [δ]; ring
          _ = y := by dsimp only [t]; rw [div_mul_cancel₀ _ hδ]; ring
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨u,t⟩ he
      rw [enlarge_apply] at he
      have htop := congrArg Prod.fst he
      have hbottom := congrArg Prod.snd he
      change L u + t • b = 0 at htop
      change c u + t * d = 0 at hbottom
      have hu : u = -(t • L.symm b) := by
        apply L.injective
        rw [map_neg, map_smul, L.apply_symm_apply]
        have equality := congrArg (fun z : X => z - t • b) htop
        simpa only [add_sub_cancel_right, zero_sub] using equality
      rw [hu, map_neg, map_smul, smul_eq_mul] at hbottom
      have ht : t * δ = 0 := by
        dsimp only [δ]
        calc
          t * (d - c (L.symm b)) = -(t * c (L.symm b)) + t * d := by ring
          _ = 0 := hbottom
      have ht₀ := (mul_eq_zero.mp ht).resolve_right hδ
      simp [hu, ht₀]
    · rintro ⟨x,y⟩
      obtain ⟨u,t,h⟩ := hsolve x y
      exact ⟨(u,t),h⟩

end Enlargement
end BasisExchange.RB
