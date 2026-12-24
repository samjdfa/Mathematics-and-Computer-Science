import P1_PrescribedSubsets.Proofs.FiniteDeletion

/-! Executable minor tests and finite chain histories. -/
namespace BasisExchange.P1.BinaryTypes

open Set
open scoped BigOperators

def independentTest {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (a : I → J → F) : Bool :=
  decide (∀ c : I → F, (∀ j, ∑ i, c i * a i j = 0) → ∀ i, c i = 0)

theorem independentTest_iff {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (a : I → J → F) : independentTest a = true ↔ LinearIndependent F a := by
  rw [independentTest, decide_eq_true_eq, Fintype.linearIndependent_iff]
  have he (c : I → F) : (∀ j, ∑ i, c i * a i j = 0) ↔ ∑ i, c i • a i = 0 := by
    constructor
    · intro h
      funext j
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h j
    · intro h j
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun h j
  simp only [he]

variable {E : Type} {X : Set E}

def legalTest [DecidableEq X] (P : Finset X) (D : Finset (Pair X)) : Bool :=
  decide (P.card = D.card) &&
    independentTest (fun (t : D) (j : P) => t.val.1 j.val) &&
    independentTest (fun (t : D) (j : P) => t.val.2 j.val)

def IsLegalFinite (P : Finset X) (D : Finset (Pair X)) : Prop :=
  P.card = D.card ∧
    LinearIndependent F (fun (t : D) (j : P) => t.val.1 j.val) ∧
    LinearIndependent F (fun (t : D) (j : P) => t.val.2 j.val)

theorem legalTest_iff [DecidableEq X] (P : Finset X) (D : Finset (Pair X)) :
    legalTest P D = true ↔ IsLegalFinite P D := by
  simp [legalTest, IsLegalFinite, independentTest_iff, and_assoc]

def projectedSet (P : Finset X) : Set E := Subtype.val '' (↑P : Set X)

private theorem projectedSet_subset (P : Finset X) : projectedSet P ⊆ X := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

private noncomputable def projectedEquiv (P : Finset X) : ↥P ≃ ↥(projectedSet P) :=
  Equiv.ofBijective (fun p => ⟨p.val.val,⟨p.val,p.property,rfl⟩⟩) (by
    refine ⟨?_,?_⟩
    · intro i j h
      exact Subtype.ext (Subtype.ext (congrArg Subtype.val h))
    · rintro ⟨e,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩)

private theorem independent_coordinates_equiv {I J J' : Type}
    (e : J ≃ J') (f : I → J' → F) :
    LinearIndependent F f ↔ LinearIndependent F (fun i j => f i (e j)) := by
  let pull : (J' → F) →ₗ[F] (J → F) :=
    LinearMap.pi fun j => LinearMap.proj (e j)
  let push : (J → F) →ₗ[F] (J' → F) :=
    LinearMap.pi fun j => LinearMap.proj (e.symm j)
  have h₁ : Function.Injective pull := by
    intro u v h
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun h i
  have h₂ : Function.Injective push := by
    intro u v h
    funext j
    obtain ⟨i,rfl⟩ := e.symm.surjective j
    exact congrFun h i
  constructor
  · intro h
    exact h.map' pull (LinearMap.ker_eq_bot.mpr h₁)
  · intro h
    have hh := h.map' push (LinearMap.ker_eq_bot.mpr h₂)
    exact hh.congr (fun i => funext fun j => congrArg (f i) (e.apply_symm_apply j))

theorem legalFinite_iff (P : Finset X) (D : Finset (Pair X)) :
    IsLegalFinite P D ↔ Legal (projectedSet P) (↑D : Set (Pair X)) := by
  classical
  let e := projectedEquiv P
  have hcard : (projectedSet P).ncard = P.card := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have transport (s : Pair X → X → F) (hsub : projectedSet P ⊆ X) :
      LinearIndepOn F (fun t (j : projectedSet P) => s t ⟨j.val,hsub j.property⟩) (↑D : Set (Pair X)) ↔
        LinearIndependent F (fun (t : D) (j : P) => s t.val j.val) := by
    exact independent_coordinates_equiv e (fun (t : D) (j : projectedSet P) =>
      s t.val ⟨j.val,hsub j.property⟩)
  constructor
  · rintro ⟨hn,hu,hv⟩
    refine ⟨projectedSet_subset P, ?_, (transport Prod.fst _).mpr hu, (transport Prod.snd _).mpr hv⟩
    simpa only [hcard,Set.ncard_coe_finset] using hn
  · rintro ⟨hsub,hn,hu,hv⟩
    exact ⟨by simpa only [hcard,Set.ncard_coe_finset] using hn,
      (transport Prod.fst hsub).mp hu, (transport Prod.snd hsub).mp hv⟩

inductive FiniteChain [DecidableEq X] [DecidableEq (Pair X)] :
    ℕ → Finset X → Finset (Pair X) → Prop
  | start : FiniteChain 0 ∅ ∅
  | step {n P D x t} : FiniteChain n P D → x ∉ P → t ∉ D →
      IsLegalFinite (insert x P) (insert t D) →
      FiniteChain (n+1) (insert x P) (insert t D)

private theorem projectedSet_insert [DecidableEq X] (P : Finset X) (x : X) :
    projectedSet (insert x P) = insert x.val (projectedSet P) := by
  simp [projectedSet,Set.image_insert_eq]

theorem finiteChain_sound [DecidableEq X] [DecidableEq (Pair X)] {n : ℕ}
    {P : Finset X} {D : Finset (Pair X)} (h : FiniteChain n P D) :
    Chain X n (projectedSet P) (↑D : Set (Pair X)) := by
  induction h with
  | start => simpa [projectedSet] using Chain.start (X := X)
  | @step n P D x t h hx ht hl ih =>
    have hlegal := (legalFinite_iff _ _).mp hl
    rw [projectedSet_insert,Finset.coe_insert] at hlegal ⊢
    refine Chain.step ih x.property ?_ ht hlegal
    rintro ⟨y,hy,he⟩
    exact hx ((Subtype.ext he) ▸ hy)

/-- Backwards exploration visits only subsets of the state currently
being tested. The terminal legal test includes both minor tests. -/
def finiteChainTest [DecidableEq X] [DecidableEq (Pair X)] :
    ℕ → Finset X → Finset (Pair X) → Bool
  | 0, P, D => decide (P = ∅ ∧ D = ∅)
  | n+1, P, D => legalTest P D &&
      ((P.product D).toList.any fun z =>
        finiteChainTest n (P.erase z.1) (D.erase z.2))

theorem finiteChainTest_iff [DecidableEq X] [DecidableEq (Pair X)]
    (n : ℕ) (P : Finset X) (D : Finset (Pair X)) :
    finiteChainTest n P D = true ↔ FiniteChain n P D := by
  induction n generalizing P D with
  | zero =>
    rw [finiteChainTest,decide_eq_true_eq]
    constructor
    · rintro ⟨rfl,rfl⟩; exact FiniteChain.start
    · intro h; cases h; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [finiteChainTest,Bool.and_eq_true,legalTest_iff,List.any_eq_true]
    constructor
    · rintro ⟨hl,⟨⟨x,t⟩,hm,h⟩⟩
      have hm' := Finset.mem_product.mp (Finset.mem_toList.mp hm)
      have hh := (ih _ _).mp h
      have hx := Finset.insert_erase hm'.1
      have ht := Finset.insert_erase hm'.2
      have hleg : IsLegalFinite (insert x (P.erase x)) (insert t (D.erase t)) := by
        rwa [hx,ht]
      simpa only [hx,ht] using
        FiniteChain.step hh (Finset.notMem_erase _ _) (Finset.notMem_erase _ _) hleg
    · intro h
      cases h with
      | @step n P D x t h hx ht hl =>
        refine ⟨hl,⟨(x,t),?_ ,?_⟩⟩
        · exact Finset.mem_toList.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_insert_self _ _,Finset.mem_insert_self _ _⟩)
        · simpa [Finset.erase_insert hx,Finset.erase_insert ht] using (ih P D).mpr h

end BasisExchange.P1.BinaryTypes

namespace BasisExchange.P1.BinaryTypes

open Set

variable {E : Type} {X : Set E}

theorem chain_has_finite_history [DecidableEq X] [DecidableEq (Pair X)] {n : ℕ}
    {P : Set E} {D : Set (Pair X)} (h : Chain X n P D) :
    ∃ C : Finset X, ∃ T : Finset (Pair X),
      projectedSet C = P ∧ (↑T : Set (Pair X)) = D ∧ FiniteChain n C T := by
  induction h with
  | start => exact ⟨∅,∅,by simp [projectedSet],by simp,FiniteChain.start⟩
  | @step n P D x t h hx hp ht hl ih =>
    obtain ⟨C,T,hC,hT,hh⟩ := ih
    let y : X := ⟨x,hx⟩
    have hy : y ∉ C := fun hc => hp (hC ▸ ⟨y,hc,rfl⟩)
    have htf : t ∉ T := fun hm => ht (hT ▸ hm)
    have hC' : projectedSet (insert y C) = insert x P := by
      rw [projectedSet_insert,hC]
    have hT' : (↑(insert t T) : Set (Pair X)) = insert t D := by rw [Finset.coe_insert,hT]
    have hlegal : IsLegalFinite (insert y C) (insert t T) :=
      (legalFinite_iff _ _).mpr (by rwa [hC',hT'])
    exact ⟨_,_,hC',hT',FiniteChain.step hh hy htf hlegal⟩

theorem finiteChain_complete [DecidableEq X] [DecidableEq (Pair X)]
    {n : ℕ} {P : Finset X} {D : Finset (Pair X)}
    (h : Chain X n (projectedSet P) (↑D : Set (Pair X))) :
    FiniteChain n P D := by
  obtain ⟨C,T,hC,hT,hh⟩ := chain_has_finite_history h
  have he : C = P := by
    apply Finset.coe_injective
    exact (Set.image_injective.mpr Subtype.val_injective) hC
  exact (Finset.coe_injective hT) ▸ he ▸ hh

/-- Exact completion test used by the pool in a deletion round. -/
def completesTest [DecidableEq X] [DecidableEq (Pair X)] [Fintype X]
    (D : Finset (Pair X)) : Bool :=
  finiteChainTest 4 Finset.univ D

theorem completesTest_iff [DecidableEq X] [DecidableEq (Pair X)] [Fintype X]
    (D : Finset (Pair X)) :
    completesTest D = true ↔ Chain X 4 X (↑D : Set (Pair X)) := by
  have hX : projectedSet (Finset.univ : Finset X) = X := by
    ext x
    constructor
    · exact fun ⟨y,_,rfl⟩ => y.property
    · exact fun h => ⟨⟨x,h⟩,Finset.mem_univ _,rfl⟩
  rw [completesTest, finiteChainTest_iff, ← hX]
  exact ⟨finiteChain_sound,finiteChain_complete⟩

end BasisExchange.P1.BinaryTypes
