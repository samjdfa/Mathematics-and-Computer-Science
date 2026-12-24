import P1_PrescribedSubsets.Proofs.PoolObstructions

namespace BasisExchange.P1.BinaryTypes

open Set Submodule
open scoped Classical

variable {E : Type} {X : Set E} [DecidableEq X] [DecidableEq (Pair X)]

def relabelFinite (a : Equiv.Perm (Pair X)) (R : FiniteFamily X) : FiniteFamily X :=
  R.image (Finset.map a.toEmbedding)

theorem mem_relabelFinite (a : Equiv.Perm (Pair X))
    (R : FiniteFamily X) (D : Finset (Pair X)) :
    D.map a.toEmbedding ∈ relabelFinite a R ↔ D ∈ R := by
  simp only [relabelFinite,Finset.mem_image]
  constructor
  · rintro ⟨S,hS,he⟩
    exact (Finset.map_injective _ he) ▸ hS
  · exact fun h => ⟨D,h,rfl⟩

theorem smallNonempty_map (a : Equiv.Perm (Pair X)) (S : Finset (Pair X)) :
    smallNonempty (S.map a.toEmbedding) = relabelFinite a (smallNonempty S) := by
  ext T
  let D := T.map a.symm.toEmbedding
  have hD : D.map a.toEmbedding = T := by
    ext t
    simp [D]
  rw [← hD,mem_relabelFinite]
  simp only [smallNonempty,Finset.mem_filter,Finset.mem_powerset,Finset.map_subset_map,
    Finset.map_nonempty,Finset.card_map]

theorem relabelPool (a : Equiv.Perm (Pair X)) (completes : Finset (Pair X) → Bool)
    (hc : ∀ D, completes (D.map a.toEmbedding) = completes D)
    (U : Finset (Pair X)) (R : FiniteFamily X) (S : Finset (Pair X)) :
    finitePool completes (U.map a.toEmbedding) (relabelFinite a R) (S.map a.toEmbedding) =
      (finitePool completes U R S).map a.toEmbedding := by
  ext d
  obtain ⟨d,rfl⟩ := a.surjective d
  simp only [finitePool,Finset.mem_filter,Finset.mem_map_equiv]
  rw [← Finset.map_insert,smallNonempty_map,hc]
  have hsub (V W : FiniteFamily X) : relabelFinite a V ⊆ relabelFinite a W ↔ V ⊆ W := by
    constructor
    · exact fun h D hD => (mem_relabelFinite a W D).mp (h ((mem_relabelFinite a V D).mpr hD))
    · intro h D hD
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hD
      exact (mem_relabelFinite a W T).mpr (h hT)
  rw [hsub]

theorem span_relabel_outer (a : Equiv.Perm (Pair X))
    (L : (X × X → F) ≃ₗ[F] (X × X → F))
    (hL : ∀ p, L (outer p) = outer (a p)) (hI : L (delta X) = delta X)
    (D : Finset (Pair X)) :
    delta X ∈ span F (outer '' (↑(D.map a.toEmbedding) : Set (Pair X))) ↔
      delta X ∈ span F (outer '' (↑D : Set (Pair X))) := by
  have himage : outer '' (↑(D.map a.toEmbedding) : Set (Pair X)) = L '' (outer '' (↑D : Set (Pair X))) := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
      exact ⟨outer q,⟨q,hq,rfl⟩,hL q⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨a p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,(hL p).symm⟩
  rw [himage,← Submodule.map_span,← hI]
  constructor
  · rintro ⟨u,hu,he⟩
    exact L.injective he ▸ hu
  · exact fun h => ⟨delta X,h,rfl⟩

theorem prune_relabel (a : Equiv.Perm (Pair X))
    {n : ℕ} (e : Fin n ≃ X × X)
    (L : (X × X → F) ≃ₗ[F] (X × X → F))
    (hL : ∀ p, L (outer p) = outer (a p)) (hI : L (delta X) = delta X)
    (completes : Finset (Pair X) → Bool)
    (hc : ∀ D, completes (D.map a.toEmbedding) = completes D)
    (U : Finset (Pair X)) (R : FiniteFamily X) :
    finitePrune e completes (U.map a.toEmbedding) (relabelFinite a R) =
      relabelFinite a (finitePrune e completes U R) := by
  ext S
  let D := S.map a.symm.toEmbedding
  have hD : D.map a.toEmbedding = S := by ext; simp [D]
  rw [← hD,mem_relabelFinite,finitePrune,finitePrune,Finset.mem_filter,Finset.mem_filter,
    mem_relabelFinite,relabelPool a completes hc, poolSpanTest_iff,poolSpanTest_iff,
    span_relabel_outer a L hL hI]
  simp

/-- If a family is homogeneous under the symmetries, a failed pool
test for an orbit representative propagates to every member
of that orbit. -/
theorem failed_pool_representative (a : Equiv.Perm (Pair X))
    {n : ℕ} (e : Fin n ≃ X × X)
    (L : (X × X → F) ≃ₗ[F] (X × X → F))
    (hL : ∀ p, L (outer p) = outer (a p)) (hI : L (delta X) = delta X)
    (completes : Finset (Pair X) → Bool)
    (hc : ∀ D, completes (D.map a.toEmbedding) = completes D)
    (U : Finset (Pair X)) (R : FiniteFamily X) (hU : U.map a.toEmbedding = U)
    (hR : relabelFinite a R = R) (S : Finset (Pair X))
    (hfail : poolSpanTest e (finitePool completes U R S) = false) :
    poolSpanTest e (finitePool completes U R (S.map a.toEmbedding)) = false := by
  have he := relabelPool a completes hc U R S
  rw [hU,hR] at he
  rw [he]
  cases h : poolSpanTest e ((finitePool completes U R S).map a.toEmbedding)
  · rfl
  · have h' := (poolSpanTest_iff e _).mpr ((span_relabel_outer a L hL hI _).mp
      ((poolSpanTest_iff e _).mp h))
    rw [hfail] at h'
    contradiction

end BasisExchange.P1.BinaryTypes
