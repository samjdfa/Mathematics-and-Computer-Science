import RB_RandomBases.Proofs.ConcreteReserveLaw

namespace BasisExchange.RB

open scoped BigOperators Classical

noncomputable section

variable {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]

abbrev InjectiveBottom (K I J : Type) [Field K] :=
  {A : Rows I K →ₗ[K] Rows (J ⊕ I) K // Function.Injective A}

private def splitInjection (A : InjectiveBottom K I J) :
    Rows I K × Rows J K ≃ₗ[K] Rows (J ⊕ I) K := by
  obtain ⟨S,hS⟩ := Submodule.exists_isCompl A.val.range
  let sumMap : Rows I K × S →ₗ[K] Rows (J ⊕ I) K :=
    A.val.comp (LinearMap.fst K _ _) + S.subtype.comp (LinearMap.snd K _ _)
  have hs : Function.Surjective sumMap := by
    intro x
    have hx : x ∈ A.val.range ⊔ S := by rw [hS.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a,⟨u,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(u,⟨v,hv⟩),rfl⟩
  have hi : Function.Injective sumMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨u,v⟩ hv
    have he : A.val u + v.val = 0 := hv
    have hr : v.val ∈ A.val.range := by
      rw [← eq_neg_of_add_eq_zero_left he,← map_neg]
      exact ⟨-u,rfl⟩
    have hz : v.val = 0 := by
      have hm : v.val ∈ A.val.range ⊓ S := ⟨hr,v.property⟩
      rwa [hS.inf_eq_bot,Submodule.mem_bot] at hm
    have hu : u = 0 := A.property (by simpa [hz] using he)
    exact Prod.ext hu (Subtype.ext hz)
  let L := LinearEquiv.ofBijective sumMap ⟨hi,hs⟩
  have hdim : Module.finrank K (Rows J K) = Module.finrank K S := by
    have h := L.finrank_eq
    simp only [Module.finrank_prod,Module.finrank_pi,Module.finrank_self,Fintype.card_sum,mul_one] at h ⊢
    omega
  exact ((LinearEquiv.refl K (Rows I K)).prodCongr (LinearEquiv.ofFinrankEq _ _ hdim)).trans L

-- This normalization is also proved directly with a chosen complement
-- so that the coordinate isomorphism is specified on the injected summand.
private theorem splitInjection_apply (A : InjectiveBottom K I J) (u : Rows I K) :
    splitInjection A (u,0) = A.val u := by
  unfold splitInjection
  dsimp only
  simp [map_zero]

private def normalizedDualEquiv (A : InjectiveBottom K I J) :
    {B : Rows (J ⊕ I) K →ₗ[K] Rows I K // ∀ u, B (A.val u) = u} ≃
      (Rows J K →ₗ[K] Rows I K) := by
  let e := splitInjection A
  let read (B : {B : Rows (J ⊕ I) K →ₗ[K] Rows I K // ∀ u, B (A.val u) = u}) :
      Rows J K →ₗ[K] Rows I K :=
    B.val.comp (e.toLinearMap.comp (LinearMap.inr K _ _))
  let assemble (C : Rows J K →ₗ[K] Rows I K) :
      {B : Rows (J ⊕ I) K →ₗ[K] Rows I K // ∀ u, B (A.val u) = u} :=
    ⟨(LinearMap.fst K _ _ + C.comp (LinearMap.snd K _ _)).comp e.symm.toLinearMap,
      fun u => by
        rw [← splitInjection_apply A u]
        change (e.symm (e (u,0))).1+C (e.symm (e (u,0))).2 = u
        rw [e.symm_apply_apply]
        simp⟩
  refine ⟨read,assemble,?_ ,?_⟩
  · intro B
    apply Subtype.ext
    ext v
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective v
    change (e.symm (e (u,w))).1+B.val (e (0,(e.symm (e (u,w))).2)) = B.val (e (u,w))
    rw [e.symm_apply_apply,show (u,w) = (u,0)+(0,w) by simp,map_add,map_add,
      splitInjection_apply A,B.property]
  · intro C
    ext w
    change (e.symm (e (0,w))).1+C (e.symm (e (0,w))).2 = C w
    rw [e.symm_apply_apply,zero_add]

/-- All injective bottom blocks have the same number of normalized
dual blocks. -/
def uniformBottomMarginalProduct :
    BlockPair K (Rows I K) (Rows (J ⊕ I) K) ≃
      InjectiveBottom K I J × (Rows J K →ₗ[K] Rows I K) where
  toFun B :=
    let A := ⟨B.bottom,fun u v h => by
      simpa only [B.normalized] using congrArg B.dual h⟩
    (A,normalizedDualEquiv A ⟨B.dual,B.normalized⟩)
  invFun z :=
    let q := (normalizedDualEquiv z.1).symm z.2
    ⟨z.1.val,q.val,q.property⟩
  left_inv B := by
    simp only
    change BlockPair.mk B.bottom ((normalizedDualEquiv _).symm
      (normalizedDualEquiv _ ⟨B.dual,B.normalized⟩)).val _ = B
    rw [Equiv.symm_apply_apply]
  right_inv z := by
    rcases z with ⟨A,C⟩
    exact Prod.ext (Subtype.ext rfl) (Equiv.apply_symm_apply (normalizedDualEquiv A) C)

theorem bottomMarginal_uniform (E : (Rows I K →ₗ[K] Rows (J ⊕ I) K) → Prop) :
    (Nat.card {b : BlockPair K (Rows I K) (Rows (J ⊕ I) K) // E b.bottom} : ℝ) /
      Nat.card (BlockPair K (Rows I K) (Rows (J ⊕ I) K)) =
    (Nat.card {a : InjectiveBottom K I J // E a.val} : ℝ) /
      Nat.card (InjectiveBottom K I J) := by
  let T := Rows J K →ₗ[K] Rows I K
  letI : Finite T := Finite.of_injective (fun A : T => (A : Rows J K → Rows I K))
    (fun _ _ h => LinearMap.ext (congrFun h))
  letI : Fintype T := Fintype.ofFinite _
  letI : Nonempty T := ⟨0⟩
  exact uniform_first_factor (uniformBottomMarginalProduct (K := K) (I := I) (J := J))
    (fun a => E a.val)

end
end BasisExchange.RB
