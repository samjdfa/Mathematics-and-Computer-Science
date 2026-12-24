import EqualBOrientations.BlockRecovery

namespace EqualBOrientations

open Finset

private theorem gadget_missing_at_least_twelve :
    ∀ x : GadgetVertex, 12 ≤
      ((univ : Finset GadgetVertex).filter fun y => y ≠ x ∧ gadgetAdj x y = false).card := by
  decide

theorem block_missing_degree_lower {r s : ℕ} (d : Fin r → Bool) (i : Fin r) (x : GadgetVertex) :
    12 ≤ (missingNeighbors (s := s) d (.inl (i, x))).card := by
  classical
  let A := (univ : Finset GadgetVertex).filter fun y => y ≠ x ∧ gadgetAdj x y = false
  have sub : A.map (blockEmbedding (s := s) i) ⊆ missingNeighbors d (.inl (i, x)) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    obtain ⟨hn, hadj⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro he
      exact hn (congrArg Prod.snd (Sum.inl.inj he))
    · exact (within_block_denseAdj d i z x).trans (by rw [show gadgetAdj z x = gadgetAdj x z by
        unfold gadgetAdj; rw [Bool.or_comm]]
        exact hadj)
  exact (gadget_missing_at_least_twelve x).trans (by simpa [A] using card_le_card sub)

theorem missing_degree_preserved {r s : ℕ} (d : Fin r → Bool)
    (e : Equiv.Perm (DenseVertex r s))
    (h : ∀ x y, denseAdj d (e x) (e y) = denseAdj d x y) (x : DenseVertex r s) :
    (missingNeighbors d (e x)).card = (missingNeighbors d x).card := by
  classical
  have he : (missingNeighbors d x).map e.toEmbedding = missingNeighbors d (e x) := by
    ext y
    constructor
    · rintro hy
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
      obtain ⟨hn, hm⟩ := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _, fun he => hn (e.injective he), (h x z).trans hm⟩
    · intro hy
      obtain ⟨hn, hm⟩ := (mem_filter.mp hy).2
      refine mem_map.mpr ⟨e.symm y, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, e.apply_symm_apply y⟩
      · intro he
        exact hn ((e.apply_symm_apply y).symm.trans (congrArg e he))
      · rw [← h, e.apply_symm_apply]
        exact hm
  rw [← he, card_map]

theorem preserves_block_vertices {r s : ℕ} (d : Fin r → Bool) (hr : 0 < r)
    (e : Equiv.Perm (DenseVertex r s))
    (h : ∀ x y, denseAdj d (e x) (e y) = denseAdj d x y) (x : BlockVertices r) :
    ∃ y : BlockVertices r, e (.inl x) = .inl y := by
  cases he : e (Sum.inl x) with
  | inl y => exact ⟨y, rfl⟩
  | inr j =>
      have hl := block_missing_degree_lower d x.1 x.2
      have hu := extra_missing_degree_le d hr j
      have eq := missing_degree_preserved d e h (Sum.inl x)
      rw [he] at eq
      omega

noncomputable def blockRestriction {r s : ℕ} (d : Fin r → Bool) (hr : 0 < r)
    (e : Equiv.Perm (DenseVertex r s))
    (h : ∀ x y, denseAdj d (e x) (e y) = denseAdj d x y) :
    Equiv.Perm (BlockVertices r) := by
  let f (x : BlockVertices r) := (preserves_block_vertices d hr e h x).choose
  have hinj : Function.Injective f := by
    intro x y he
    have hx := (preserves_block_vertices d hr e h x).choose_spec
    have hy := (preserves_block_vertices d hr e h y).choose_spec
    exact Sum.inl.inj (e.injective (hx.trans ((congrArg Sum.inl he).trans hy.symm)))
  exact Equiv.ofBijective f (Finite.bijective_of_injective hinj)

theorem blockRestriction_apply {r s : ℕ} (d : Fin r → Bool) (hr : 0 < r)
    (e : Equiv.Perm (DenseVertex r s))
    (h : ∀ x y, denseAdj d (e x) (e y) = denseAdj d x y) (x : BlockVertices r) :
    e (.inl x) = .inl (blockRestriction d hr e h x) :=
  (preserves_block_vertices d hr e h x).choose_spec

private theorem commonMissing_card_preserved {r s : ℕ} (d : Fin r → Bool)
    (p : Equiv.Perm (BlockVertices r))
    (h : ∀ x y, denseAdj (s := s) d (.inl (p x)) (.inl (p y)) = denseAdj d (.inl x) (.inl y))
    (x y : BlockVertices r) :
    (commonMissing (s := s) d (p x) (p y)).card = (commonMissing (s := s) d x y).card := by
  classical
  have he : (commonMissing (s := s) d x y).map p.toEmbedding = commonMissing d (p x) (p y) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
      obtain ⟨nx, ny, hx, hy⟩ := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _, fun he => nx (p.injective he),
        fun he => ny (p.injective he), (h x w).trans hx, (h y w).trans hy⟩
    · intro hz
      obtain ⟨nx, ny, hx, hy⟩ := (mem_filter.mp hz).2
      refine mem_map.mpr ⟨p.symm z, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_⟩,
        p.apply_symm_apply z⟩
      · intro he
        exact nx ((p.apply_symm_apply z).symm.trans (congrArg p he))
      · intro he
        exact ny ((p.apply_symm_apply z).symm.trans (congrArg p he))
      · rw [← h, p.apply_symm_apply]
        exact hx
      · rw [← h, p.apply_symm_apply]
        exact hy
  rw [← he, card_map]

/-- Preservation of the common-neighbor recovery relation induces a
permutation on blocks, independently of any labeling of their vertices. -/
theorem block_partition_preserved {r s : ℕ} (d : Fin r → Bool)
    (p : Equiv.Perm (BlockVertices r))
    (h : ∀ x y, denseAdj (s := s) d (.inl (p x)) (.inl (p y)) = denseAdj d (.inl x) (.inl y)) :
    ∃ e : Equiv.Perm (Fin r), ∀ i x, (p (i, x)).1 = e i := by
  have pathMap (q : BlockVertices r → BlockVertices r)
      (hq : ∀ x y, recoveryEdge (s := s) d x y → recoveryEdge (s := s) d (q x) (q y))
      {x y} (path : Relation.ReflTransGen (recoveryEdge (s := s) d) x y) :
      Relation.ReflTransGen (recoveryEdge (s := s) d) (q x) (q y) := by
    induction path with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (hq _ _ hstep)
  have hinv (x y) : recoveryEdge (s := s) d (p x) (p y) ↔ recoveryEdge (s := s) d x y := by
    unfold recoveryEdge
    rw [commonMissing_card_preserved d p h]
  let e (i : Fin r) := (p (i, terminal false)).1
  have preserves (x y : BlockVertices r) : (p x).1 = (p y).1 ↔ x.1 = y.1 := by
    constructor
    · intro he
      have hp := (recovery_components (s := s) d (p x) (p y)).2 he
      have hm := pathMap p.symm (fun a b hab => (hinv (p.symm a) (p.symm b)).mp (by simpa using hab)) hp
      exact (recovery_components (s := s) d x y).mp (by simpa using hm)
    · intro he
      have hx := (recovery_components (s := s) d x y).2 he
      exact (recovery_components (s := s) d (p x) (p y)).mp
        (pathMap p (fun a b hab => (hinv a b).2 hab) hx)
  have hinj : Function.Injective e := fun i j he => (preserves (i, terminal false) (j, terminal false)).mp he
  exact ⟨Equiv.ofBijective e (Finite.bijective_of_injective hinj),
    fun i x => (preserves (i, x) (i, terminal false)).2 rfl⟩

end EqualBOrientations
