import P1_PrescribedSubsets.Proofs.DeletionSymmetry
import P1_PrescribedSubsets.Proofs.IndexedReplay

namespace BasisExchange.P1.BinaryTypes
open Set Submodule

variable {E : Type} {X : Set E} [Fintype E] [Fintype X]
  [DecidableEq X] [DecidableEq (Pair X)] {n : ℕ}

def permutePair (σ : Equiv.Perm X) : Equiv.Perm (Pair X) where
  toFun v := (v.1 ∘ σ.symm,v.2 ∘ σ.symm)
  invFun v := (v.1 ∘ σ,v.2 ∘ σ)
  left_inv v := by ext j <;> simp [Function.comp_def]
  right_inv v := by ext j <;> simp [Function.comp_def]

def permuteTensor (σ : Equiv.Perm X) : (X × X → F) ≃ₗ[F] (X × X → F) where
  toFun f := f ∘ (σ.symm.prodCongr σ.symm)
  invFun f := f ∘ (σ.prodCongr σ)
  left_inv f := by funext j; simp [Function.comp_def]
  right_inv f := by funext j; simp [Function.comp_def]
  map_add' f g := rfl
  map_smul' c f := rfl

def swapTensor : (X × X → F) ≃ₗ[F] (X × X → F) where
  toFun f j := f j.swap
  invFun f j := f j.swap
  left_inv f := by funext j; simp
  right_inv f := by funext j; simp
  map_add' f g := rfl
  map_smul' c f := rfl

theorem permuteTensor_outer (σ : Equiv.Perm X) (p : Pair X) :
    permuteTensor σ (outer p) = outer (permutePair σ p) := rfl

theorem permuteTensor_delta (σ : Equiv.Perm X) : permuteTensor σ (delta X) = delta X := by
  funext j
  simp [permuteTensor,delta,σ.symm.injective.eq_iff]

theorem swapTensor_outer (p : Pair X) :
    swapTensor (outer p) = outer ((Equiv.prodComm (X → F) (X → F)) p) := by
  funext j
  exact mul_comm _ _

theorem swapTensor_delta : swapTensor (delta X) = delta X := by
  funext j
  simp [swapTensor,delta,eq_comm]

private def relabelSubtype {T : Type} (a : Equiv.Perm T) (S : Finset T) :
    ↥S ≃ ↥(S.map a.toEmbedding) where
  toFun s := ⟨a s.val,Finset.mem_map.mpr ⟨s.val,s.property,rfl⟩⟩
  invFun s := ⟨a.symm s.val,by
    obtain ⟨t,ht,he⟩ := Finset.mem_map.mp s.property
    have he' : t = a.symm s.val := by simpa using congrArg a.symm he
    exact he' ▸ ht⟩
  left_inv s := Subtype.ext (a.symm_apply_apply _)
  right_inv s := Subtype.ext (a.apply_symm_apply _)

private theorem independent_transport {I I' J J' : Type}
    (a : I ≃ I') (b : J ≃ J') (f : I → J → F) (g : I' → J' → F)
    (he : ∀ i j, g (a i) (b j) = f i j) (hf : LinearIndependent F f) :
    LinearIndependent F g := by
  let L : (J → F) →ₗ[F] (J' → F) := LinearMap.pi fun j => LinearMap.proj (b.symm j)
  have hL : Function.Injective L := by
    intro u v h
    funext j
    simpa [L] using congrFun h (b j)
  have h := (hf.map' L (LinearMap.ker_eq_bot.mpr hL)).comp a.symm a.symm.injective
  apply h.congr
  intro i
  funext j
  simpa [L,Function.comp_def] using (he (a.symm i) (b.symm j)).symm

private theorem legal_permute (σ : Equiv.Perm X)
    {P : Finset X} {D : Finset (Pair X)} (h : IsLegalFinite P D) :
    IsLegalFinite (P.map σ.toEmbedding) (D.map (permutePair σ).toEmbedding) := by
  refine ⟨by simpa using h.1,?_,?_⟩
  · exact independent_transport (relabelSubtype (permutePair σ) D) (relabelSubtype σ P)
      _ _ (fun i j => by simp [relabelSubtype,permutePair]) h.2.1
  · exact independent_transport (relabelSubtype (permutePair σ) D) (relabelSubtype σ P)
      _ _ (fun i j => by simp [relabelSubtype,permutePair]) h.2.2

private theorem legal_swap {P : Finset X} {D : Finset (Pair X)} (h : IsLegalFinite P D) :
    IsLegalFinite P (D.map (Equiv.prodComm (X → F) (X → F)).toEmbedding) := by
  refine ⟨by simpa using h.1,?_,?_⟩
  · exact independent_transport (relabelSubtype (Equiv.prodComm _ _) D) (Equiv.refl _)
      _ _ (fun _ _ => rfl) h.2.2
  · exact independent_transport (relabelSubtype (Equiv.prodComm _ _) D) (Equiv.refl _)
      _ _ (fun _ _ => rfl) h.2.1

private theorem chain_permute (σ : Equiv.Perm X)
    {t : ℕ} {P : Finset X} {D : Finset (Pair X)} (h : FiniteChain t P D) :
    FiniteChain t (P.map σ.toEmbedding) (D.map (permutePair σ).toEmbedding) := by
  induction h with
  | start => simpa using (FiniteChain.start (X := X))
  | @step t P D j p h hj hp hl ih =>
    simp only [Finset.map_insert] at *
    exact FiniteChain.step ih (by simpa using hj) (by simpa using hp)
      (by simpa only [Finset.map_insert] using legal_permute σ hl)

private theorem chain_swap {t : ℕ} {P : Finset X} {D : Finset (Pair X)}
    (h : FiniteChain t P D) :
    FiniteChain t P (D.map (Equiv.prodComm (X → F) (X → F)).toEmbedding) := by
  induction h with
  | start => simpa using (FiniteChain.start (X := X))
  | @step t P D j p h hj hp hl ih =>
    rw [Finset.map_insert]
    exact FiniteChain.step ih hj (by simpa using hp)
      (by simpa only [Finset.map_insert] using legal_swap hl)

private theorem permutePair_symm (σ : Equiv.Perm X) :
    permutePair σ.symm = (permutePair σ).symm := by ext; rfl

private theorem map_erase_univ (σ : Equiv.Perm X) (j : X) :
    ((Finset.univ : Finset X).erase j).map σ.toEmbedding = Finset.univ.erase (σ j) := by
  ext i
  obtain ⟨i,rfl⟩ := σ.surjective i
  simp [σ.injective.eq_iff]

theorem lastCompletes_permute (σ : Equiv.Perm X) (D : Finset (Pair X)) (p : Pair X) :
    lastCompletes (D.map (permutePair σ).toEmbedding) (permutePair σ p) = lastCompletes D p := by
  have h₁ (σ' : Equiv.Perm X) (S : Finset (Pair X)) (d : Pair X) :
      lastCompletes S d = true →
        lastCompletes (S.map (permutePair σ').toEmbedding) (permutePair σ' d) = true := by
    intro h
    obtain ⟨hd,hlegal,j,hc⟩ := (lastCompletes_iff S d).mp h
    apply (lastCompletes_iff _ _).mpr
    refine ⟨by simpa using hd,?_,σ' j,?_⟩
    · simpa [Finset.map_insert] using legal_permute σ' hlegal
    · simpa only [map_erase_univ] using chain_permute σ' hc
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by
    simpa [permutePair_symm,Finset.map_map] using h₁ σ.symm _ _ h,h₁ σ D p⟩

theorem lastCompletes_swap (D : Finset (Pair X)) (p : Pair X) :
    let a := Equiv.prodComm (X → F) (X → F)
    lastCompletes (D.map a.toEmbedding) (a p) = lastCompletes D p := by
  let a := Equiv.prodComm (X → F) (X → F)
  have h₁ (S : Finset (Pair X)) (d : Pair X) :
      lastCompletes S d = true → lastCompletes (S.map a.toEmbedding) (a d) = true := by
    intro h
    obtain ⟨hd,hl,j,hc⟩ := (lastCompletes_iff S d).mp h
    exact (lastCompletes_iff _ _).mpr ⟨by simpa using hd,by
      simpa [a,Finset.map_insert] using legal_swap hl,j,chain_swap hc⟩
  have hInv : a.symm = a := rfl
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by
    simpa [← hInv,Finset.map_map,a] using h₁ _ _ h,h₁ D p⟩

structure PoolSymmetry (X : Set E) [Fintype X] [DecidableEq X] [DecidableEq (Pair X)] where
  pairs : Equiv.Perm (Pair X)
  tensor : (X × X → F) ≃ₗ[F] (X × X → F)
  outer_map : ∀ p, tensor (outer p) = outer (pairs p)
  delta_map : tensor (delta X) = delta X
  completion_map : ∀ S d, lastCompletes (S.map pairs.toEmbedding) (pairs d) = lastCompletes S d

def permutationPoolSymmetry (σ : Equiv.Perm X) : PoolSymmetry X :=
  ⟨permutePair σ,permuteTensor σ,permuteTensor_outer σ,permuteTensor_delta σ,lastCompletes_permute σ⟩

def swappingPoolSymmetry : PoolSymmetry X :=
  ⟨Equiv.prodComm _ _,swapTensor,swapTensor_outer,swapTensor_delta,lastCompletes_swap⟩

def PoolSymmetry.trans (A B : PoolSymmetry X) : PoolSymmetry X where
  pairs := A.pairs.trans B.pairs
  tensor := A.tensor.trans B.tensor
  outer_map p := by simp [A.outer_map,B.outer_map]
  delta_map := by simp [A.delta_map,B.delta_map]
  completion_map S d := by
    rw [show (A.pairs.trans B.pairs).toEmbedding = A.pairs.toEmbedding.trans B.pairs.toEmbedding from rfl,
      ← Finset.map_map]
    exact (B.completion_map _ _).trans (A.completion_map _ _)

theorem manuscriptPool_map (A : PoolSymmetry X) (U : Finset (Pair X)) (R : FiniteFamily X)
    (S : Finset (Pair X)) :
    manuscriptPool (U.map A.pairs.toEmbedding) (relabelFinite A.pairs R) (S.map A.pairs.toEmbedding) =
      (manuscriptPool U R S).map A.pairs.toEmbedding := by
  ext p
  obtain ⟨p,rfl⟩ := A.pairs.surjective p
  simp only [manuscriptPool,Finset.mem_filter,Finset.mem_map_equiv]
  rw [← Finset.map_insert,smallNonempty_map,A.completion_map]
  have he : relabelFinite A.pairs (smallNonempty (insert p S)) ⊆ relabelFinite A.pairs R ↔
      smallNonempty (insert p S) ⊆ R := by
    constructor
    · exact fun h D hD => (mem_relabelFinite A.pairs R D).mp
        (h ((mem_relabelFinite A.pairs _ D).mpr hD))
    · intro h D hD
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hD
      exact (mem_relabelFinite A.pairs R _).mpr (h hT)
  rw [he]

theorem spanTest_map (A : PoolSymmetry X) (e : Fin n ≃ X × X) (S : Finset (Pair X)) :
    poolSpanTest e (S.map A.pairs.toEmbedding) = poolSpanTest e S := by
  apply Bool.eq_iff_iff.mpr
  rw [poolSpanTest_iff,poolSpanTest_iff]
  exact span_relabel_outer A.pairs A.tensor A.outer_map A.delta_map S

theorem manuscriptPrune_map (A : PoolSymmetry X) (e : Fin n ≃ X × X)
    (U : Finset (Pair X)) (R : FiniteFamily X) :
    manuscriptPrune e (U.map A.pairs.toEmbedding) (relabelFinite A.pairs R) =
      relabelFinite A.pairs (manuscriptPrune e U R) := by
  classical
  ext S
  let D := S.map A.pairs.symm.toEmbedding
  have he : D.map A.pairs.toEmbedding = S := by ext p; simp [D,Finset.map_map]
  rw [← he,mem_relabelFinite,manuscriptPrune,manuscriptPrune,Finset.mem_filter,Finset.mem_filter,
    mem_relabelFinite,smallNonempty_map]
  apply and_congr_right
  intro _
  constructor
  · intro h T hT
    have hp := h _ ((mem_relabelFinite A.pairs _ _).mpr hT)
    rwa [manuscriptPool_map,spanTest_map] at hp
  · intro h T hT
    obtain ⟨D',hD',rfl⟩ := Finset.mem_image.mp hT
    rw [manuscriptPool_map,spanTest_map]
    exact h _ hD'

private theorem initialFinite_map (a : Equiv.Perm (Pair X)) (U : Finset (Pair X)) :
    relabelFinite a (initialFinite U) = initialFinite (U.map a.toEmbedding) := by
  ext S
  let D := S.map a.symm.toEmbedding
  have he : D.map a.toEmbedding = S := by ext p; simp [D,Finset.map_map]
  rw [← he,mem_relabelFinite,mem_initialFinite,mem_initialFinite]
  simp

theorem manuscriptRounds_invariant (A : PoolSymmetry X) (e : Fin n ≃ X × X)
    (U : Finset (Pair X)) (hU : U.map A.pairs.toEmbedding = U) (k : ℕ) :
    relabelFinite A.pairs (((manuscriptPrune e U)^[k]) (initialFinite U)) =
      ((manuscriptPrune e U)^[k]) (initialFinite U) := by
  induction k with
  | zero => simpa [initialFinite_map,hU]
  | succ k ih =>
    rw [Function.iterate_succ_apply',← manuscriptPrune_map,hU,ih]

/-- Representative membership can be used for any retained state
without testing any further members of its orbit. -/
theorem rounds_orbit_iff (A : PoolSymmetry X) (e : Fin n ≃ X × X)
    (U : Finset (Pair X)) (hU : U.map A.pairs.toEmbedding = U) (k : ℕ)
    (S : Finset (Pair X)) :
    let R := ((manuscriptPrune e U)^[k]) (initialFinite U)
    S.map A.pairs.toEmbedding ∈ R ↔ S ∈ R := by
  dsimp only
  rw [← manuscriptRounds_invariant A e U hU k,mem_relabelFinite]

end BasisExchange.P1.BinaryTypes
