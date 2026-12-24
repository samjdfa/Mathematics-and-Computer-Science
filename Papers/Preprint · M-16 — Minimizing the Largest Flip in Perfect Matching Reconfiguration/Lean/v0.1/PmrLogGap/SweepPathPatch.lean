import PmrLogGap.SweepRecords

namespace PmrLogGap.Boundary

variable {E V : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]

/-- Original labelled edges of a suffix path with n+1 edges.
Orientation of a stored edge is irrelevant to incidence. -/
structure SuffixPath (l r : E → V) (n : ℕ) where
  vertex : Fin (n+2) ↪ V
  edge : Fin (n+1) ↪ E
  endpoints : ∀ i, (l (edge i)=vertex i.castSucc ∧ r (edge i)=vertex i.succ) ∨
    (r (edge i)=vertex i.castSucc ∧ l (edge i)=vertex i.succ)

namespace SuffixPath

variable {l r : E → V} {n : ℕ} (P : SuffixPath l r n)

noncomputable def edges : Finset E := Finset.univ.map P.edge

noncomputable def chosen (m : Fin (n+1) → Bool) : Finset E :=
  (Finset.univ.filter (fun i => m i=true)).map P.edge

theorem chosen_subset_edges (m : Fin (n+1) → Bool) : P.chosen m⊆P.edges := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
  exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem touches_edge (i : Fin (n+1)) (x : V) :
    Touches l r x (P.edge i) ↔ P.vertex i.castSucc=x ∨ P.vertex i.succ=x := by
  rcases P.endpoints i with ⟨hL,hR⟩|⟨hL,hR⟩ <;>
    simp [Touches,hL,hR,or_comm]

theorem incident_chosen_vertex (m : Fin (n+1) → Bool) (j : Fin (n+2)) :
    incident l r (P.chosen m) (P.vertex j)=
      (Finset.univ.filter (fun i => m i=true ∧ (i.castSucc=j ∨ i.succ=j))).map P.edge := by
  classical
  ext e
  simp only [incident,chosen,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,hm,rfl⟩,h⟩
    exact ⟨i,hm,((P.touches_edge i _).mp h).elim
      (fun h => Or.inl (P.vertex.injective h)) (fun h => Or.inr (P.vertex.injective h)),rfl⟩
  · rintro ⟨i,hm,he,rfl⟩
    exact ⟨⟨i,hm,rfl⟩,(P.touches_edge i _).mpr (he.elim
      (fun h => Or.inl (congrArg P.vertex h)) (fun h => Or.inr (congrArg P.vertex h)))⟩

theorem incident_chosen_nonvertex (m : Fin (n+1) → Bool) {x : V} (hx : x∉Set.range P.vertex) :
    incident l r (P.chosen m) x=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hc,hT⟩ := Finset.mem_filter.mp he
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hc
  exact ((P.touches_edge i x).mp hT).elim
    (fun h => hx ⟨i.castSucc,h⟩) (fun h => hx ⟨i.succ,h⟩)

theorem incident_chosen_first (m : Fin (n+1) → Bool) :
    (incident l r (P.chosen m) (P.vertex 0)).card=if m 0 then 1 else 0 := by
  classical
  rw [P.incident_chosen_vertex,Finset.card_map]
  have he : (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => m i=true ∧ (i.castSucc=0 ∨ i.succ=0))=
      if m 0 then {0} else ∅ := by
    ext i
    have h : i.castSucc=0 ∨ i.succ=0 ↔ i=0 := by
      constructor
      · rintro (h|h)
        · exact Fin.ext (congrArg Fin.val h)
        · have hl := congrArg Fin.val h
          omega
      · rintro rfl
        exact Or.inl rfl
    rw [Finset.mem_filter,h]
    cases hm : m 0 <;> simp [hm] <;>
      (first | exact fun h => h | constructor <;> rintro ⟨h,rfl⟩ <;> simp_all)
  rw [he]
  split <;> simp

theorem incident_chosen_last (m : Fin (n+1) → Bool) :
    (incident l r (P.chosen m) (P.vertex (Fin.last (n+1)))).card=if m (Fin.last n) then 1 else 0 := by
  classical
  rw [P.incident_chosen_vertex,Finset.card_map]
  have he : (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => m i=true ∧ (i.castSucc=Fin.last (n+1) ∨ i.succ=Fin.last (n+1)))=
      if m (Fin.last n) then {Fin.last n} else ∅ := by
    ext i
    have h : i.castSucc=Fin.last (n+1) ∨ i.succ=Fin.last (n+1) ↔ i=Fin.last n := by
      constructor
      · rintro (h|h)
        · have hl := congrArg Fin.val h
          have hi := i.isLt
          change i.val=n+1 at hl
          omega
        · apply Fin.ext
          have hl := congrArg Fin.val h
          change i.val+1=n+1 at hl
          simp
          omega
      · rintro rfl
        exact Or.inr (Fin.ext rfl)
    rw [Finset.mem_filter,h]
    cases hm : m (Fin.last n)
    · simp [hm]
      intro hi
      rw [hi] at *
      simp_all
    · simp only [hm,if_true,Finset.mem_univ,true_and,Finset.mem_singleton,and_iff_right_iff_imp]
      exact fun h => h ▸ hm
  rw [he]
  split <;> simp

theorem incident_chosen_inside (m : Fin (n+1) → Bool) (hm : PathCover m) (i : Fin n) :
    (incident l r (P.chosen m) (P.vertex i.castSucc.succ)).card=1 := by
  classical
  rw [P.incident_chosen_vertex,Finset.card_map]
  have hAdj (j : Fin (n+1)) :
      (j.castSucc=i.castSucc.succ ∨ j.succ=i.castSucc.succ) ↔
      (j=i.succ ∨ j=i.castSucc) := by
    constructor
    · rintro (h|h)
      · exact Or.inl (Fin.ext (congrArg Fin.val h))
      · exact Or.inr (Fin.ext (by have hh := congrArg Fin.val h; dsimp at hh; omega))
    · rintro (rfl|rfl)
      · exact Or.inl (Fin.ext rfl)
      · exact Or.inr rfl
  have hFilter :
      (Finset.univ : Finset (Fin (n+1))).filter (fun j =>
        m j=true ∧ (j.castSucc=i.castSucc.succ ∨ j.succ=i.castSucc.succ)) =
      {if m i.castSucc then i.castSucc else i.succ} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hAdj,Finset.mem_singleton]
    constructor
    · rintro ⟨h,rfl|rfl⟩
      · rw [hm i] at h
        cases he : m i.castSucc <;> simp_all
      · simp [h]
    · intro h
      cases he : m i.castSucc <;> simp only [he,if_true,Bool.false_eq_true,if_false] at h <;>
        subst j <;> simp [he,hm i]
  rw [hFilter,Finset.card_singleton]

/-- Equal endpoint choices preserve every incident degree when
replacing a shortened path by its original alternating path. -/
theorem chosen_degree_eq (m m' : Fin (n+1) → Bool) (hm : PathCover m) (hm' : PathCover m')
    (h₀ : m 0=m' 0) (h₁ : m (Fin.last n)=m' (Fin.last n)) :
    ∀ x, (incident l r (P.chosen m) x).card=(incident l r (P.chosen m') x).card := by
  classical
  intro x
  by_cases h : x∈Set.range P.vertex
  · obtain ⟨j,rfl⟩ := h
    by_cases h₀' : j.val=0
    · have hj : j=0 := Fin.ext h₀'
      subst j
      rw [P.incident_chosen_first,P.incident_chosen_first,h₀]
    · by_cases h₁' : j.val=n+1
      · have hj : j=Fin.last (n+1) := Fin.ext h₁'
        subst j
        rw [P.incident_chosen_last,P.incident_chosen_last,h₁]
      · let i : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
        have hi : i.castSucc.succ=j := Fin.ext (by dsimp [i]; omega)
        rw [← hi,P.incident_chosen_inside m hm,P.incident_chosen_inside m' hm']
  · rw [P.incident_chosen_nonvertex m h,P.incident_chosen_nonvertex m' h]

private theorem incident_union_card (l r : E → V) (S T : Finset E) (x : V) (h : Disjoint S T) :
    (incident l r (S∪T) x).card=(incident l r S x).card+(incident l r T x).card := by
  classical
  have he : incident l r (S∪T) x=incident l r S x ∪ incident l r T x := by
    ext e
    simp [incident]
    tauto
  rw [he,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro e hs ht
  exact (Finset.disjoint_left.mp h) (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1

/-- A lifted alternating suffix path can be joined to any fixed
outside edges. Every incident coverage count is preserved, so the
operation also works at a terminal deleted in one matching. -/
theorem patch_preserves_cover (d : V → Prop) [DecidablePred d]
    (outside : Finset E) (hDis : Disjoint outside P.edges)
    (m m' : Fin (n+1) → Bool) (hm : PathCover m) (hm' : PathCover m')
    (h₀ : m 0=m' 0) (h₁ : m (Fin.last n)=m' (Fin.last n))
    (h : CoversExactly l r d (outside∪P.chosen m)) :
    CoversExactly l r d (outside∪P.chosen m') := by
  intro x
  rw [incident_union_card l r outside _ x (hDis.mono_right (P.chosen_subset_edges m')),
    ← P.chosen_degree_eq m m' hm hm' h₀ h₁ x,
    ← incident_union_card l r outside _ x (hDis.mono_right (P.chosen_subset_edges m))]
  exact h x

end SuffixPath
end PmrLogGap.Boundary
