import RB_RandomBases.Proofs.TailRank

/-! The split-block law and the product decomposition of leading columns. -/
namespace BasisExchange.RB

open scoped Classical

section NormalizedBlock

variable {K U W : Type} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

/-- A bottom block and its inverse-dual block satisfy this normalized
pair of linear maps. -/
structure BlockPair (K U W : Type) [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] where
  bottom : U →ₗ[K] W
  dual : W →ₗ[K] U
  normalized : ∀ u, dual (bottom u) = u

def BlockPair.split (p : BlockPair K U W) : W ≃ₗ[K] U × LinearMap.ker p.dual where
  toFun w := (p.dual w, ⟨w - p.bottom (p.dual w), by
    change p.dual (w - p.bottom (p.dual w)) = 0
    simp [p.normalized]⟩)
  invFun u := p.bottom u.1 + u.2.val
  left_inv w := by abel
  right_inv u := by
    have hz : p.dual u.2.val = 0 := u.2.property
    have hd : p.dual (p.bottom u.1 + u.2.val) = u.1 := by simp [p.normalized,hz]
    exact Prod.ext hd (Subtype.ext (by
      change p.bottom u.1 + u.2.val - p.bottom (p.dual (p.bottom u.1 + u.2.val)) = _
      rw [hd]
      abel))
  map_add' u v := by
    apply Prod.ext (map_add _ _ _)
    apply Subtype.ext
    change u+v-p.bottom (p.dual (u+v)) =
      (u-p.bottom (p.dual u))+(v-p.bottom (p.dual v))
    simp only [map_add]
    abel
  map_smul' c u := by
    apply Prod.ext (map_smul _ _ _)
    apply Subtype.ext
    change c • u - p.bottom (p.dual (c • u)) = c • (u-p.bottom (p.dual u))
    rw [map_smul,map_smul,smul_sub]

abbrev BlockCompletion (M : Type) [AddCommGroup M] [Module K M] (p : BlockPair K U W) :=
  {e : M × U ≃ₗ[K] W // (∀ u, e (0,u) = p.bottom u) ∧ ∀ m, p.dual (e (m,0)) = 0}

/-- For specified paired bottom blocks, a completion is exactly a basis
isomorphism of the dual block's kernel. -/
def completionKernelEquiv {M : Type} [AddCommGroup M] [Module K M]
    (p : BlockPair K U W) : BlockCompletion M p ≃ (M ≃ₗ[K] LinearMap.ker p.dual) := by
  let kernelMap (e : BlockCompletion M p) : M →ₗ[K] LinearMap.ker p.dual :=
    (e.val.toLinearMap.comp (LinearMap.inl K M U)).codRestrict _ e.property.2
  have kb (e : BlockCompletion M p) : Function.Bijective (kernelMap e) := by
    constructor
    · intro a b he
      have he' := congrArg Subtype.val he
      exact congrArg Prod.fst (e.val.injective he')
    · intro w
      obtain ⟨⟨m,u⟩,he⟩ := e.val.surjective w.val
      have hsum : e.val (m,u) = e.val (m,0) + p.bottom u := by
        rw [← e.property.1 u,← map_add]
        congr 1
        exact Prod.ext (add_zero _) (zero_add _)
      have hdu : u = 0 := by
        have hh := congrArg p.dual he
        rw [hsum,map_add,e.property.2,p.normalized,zero_add] at hh
        exact hh.trans w.property
      subst u
      exact ⟨m,Subtype.ext he⟩
  let insertKernel (e : M ≃ₗ[K] LinearMap.ker p.dual) : BlockCompletion M p := by
    refine ⟨(e.prodCongr (LinearEquiv.refl K U)).trans
      ((LinearEquiv.prodComm K _ _).trans p.split.symm),?_ ,?_⟩
    · intro u
      change p.bottom u + (e 0).val = p.bottom u
      rw [map_zero,Submodule.coe_zero,add_zero]
    · intro m
      change p.dual (p.bottom 0 + (e m).val) = 0
      rw [map_zero,zero_add]
      exact (e m).property
  refine ⟨fun e => LinearEquiv.ofBijective (kernelMap e) (kb e),insertKernel,?_ ,?_⟩
  · intro e
    apply Subtype.ext
    ext z
    obtain ⟨m,u⟩ := z
    change p.bottom u + e.val (m,0) = e.val (m,u)
    rw [← e.property.1 u, ← map_add]
    congr 1
    exact Prod.ext (zero_add _) (add_zero _)
  · intro e
    ext m
    apply Subtype.ext
    change p.bottom 0 + (e m).val = (e m).val
    rw [map_zero,zero_add]

end NormalizedBlock

section LeadingLaw

variable {K L R W I A Tail : Type} [Field K] [AddCommGroup L] [Module K L]
  [AddCommGroup R] [Module K R] [AddCommGroup W] [Module K W]

/-- Prefix A, good tail A, and the full dual right-inverse block B. -/
abbrev GoodBottomSamples
    (left : A → L →ₗ[K] W) (right : Tail → R →ₗ[K] W) (target : I → W) :=
  Σ a : A, Σ tail : Tail, Completion (left a) (right tail) target

/-- Under the good-tail event, the two leading blocks are independent
uniform coordinates of the sample. The remaining factor stores the
good tail and arbitrary kernel translations of the right-inverse rows. -/
noncomputable def leadingProduct
    (left : A → L →ₗ[K] W) (right : Tail → R →ₗ[K] W)
    (onto : ∀ t, Function.Surjective (right t)) (target : I → W) :
    GoodBottomSamples left right target ≃
      (A × (I → L)) × (Σ tail : Tail, I → LinearMap.ker (right tail)) := by
  let e (a : A) (tail : Tail) := tailCompletionEquiv (left a) (right tail) (onto tail) target
  exact {
    toFun := fun s => ((s.1,(e s.1 s.2.1 s.2.2).1),⟨s.2.1,(e s.1 s.2.1 s.2.2).2⟩)
    invFun := fun s => ⟨s.1.1,s.2.1,(e s.1.1 s.2.1).symm (s.1.2,s.2.2)⟩
    left_inv := by
      rintro ⟨a,t,x⟩
      change ⟨a,t,(e a t).symm (e a t x)⟩ = ⟨a,t,x⟩
      rw [(e a t).symm_apply_apply]
    right_inv := by
      rintro ⟨⟨a,b⟩,t,k⟩
      change ((a,((e a t) ((e a t).symm (b,k))).1),
        ⟨t,((e a t) ((e a t).symm (b,k))).2⟩) = ((a,b),⟨t,k⟩)
      rw [(e a t).apply_symm_apply] }

end LeadingLaw
end BasisExchange.RB

namespace BasisExchange.RB

open scoped Classical

/-- A product decomposition makes its first factor uniform, even when
the second factor itself records correlated tail coordinates. -/
theorem uniform_first_factor {Ω A B : Type} [Fintype B] [Nonempty B]
    (e : Ω ≃ A × B) (P : A → Prop) :
    (Nat.card {s : Ω // P (e s).1} : ℝ) / Nat.card Ω =
      (Nat.card {a : A // P a} : ℝ) / Nat.card A := by
  let f : {s : Ω // P (e s).1} ≃ {a : A // P a} × B :=
    { toFun := fun s => (⟨(e s.val).1,s.property⟩,(e s.val).2)
      invFun := fun p => ⟨e.symm (p.1.val,p.2),by
        rw [e.apply_symm_apply]
        exact p.1.property⟩
      left_inv := fun s => Subtype.ext (e.symm_apply_apply s.val)
      right_inv := by
        rintro ⟨⟨a,ha⟩,b⟩
        dsimp only
        apply Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (a,b))))
        exact congrArg Prod.snd (e.apply_symm_apply (a,b)) }
  rw [Nat.card_congr e,Nat.card_congr f,Nat.card_prod,Nat.card_prod]
  simp only [Nat.cast_mul]
  have hn : (Nat.card B : ℝ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := B)))
  exact mul_div_mul_right _ _ hn

variable {K L R W I A Tail : Type} [Field K] [AddCommGroup L] [Module K L]
  [AddCommGroup R] [Module K R] [AddCommGroup W] [Module K W]

theorem leadingPair_uniform
    (left : A → L →ₗ[K] W) (right : Tail → R →ₗ[K] W)
    (onto : ∀ t, Function.Surjective (right t)) (target : I → W)
    [Fintype (Σ t : Tail, I → LinearMap.ker (right t))]
    [Nonempty (Σ t : Tail, I → LinearMap.ker (right t))]
    (E : A × (I → L) → Prop) :
    (Nat.card {s : GoodBottomSamples left right target //
      E (s.1,fun i => (s.2.2.val i).1)} : ℝ) / Nat.card (GoodBottomSamples left right target) =
      (Nat.card {v : A × (I → L) // E v} : ℝ) / Nat.card (A × (I → L)) :=
  uniform_first_factor (leadingProduct left right onto target) E

end BasisExchange.RB
