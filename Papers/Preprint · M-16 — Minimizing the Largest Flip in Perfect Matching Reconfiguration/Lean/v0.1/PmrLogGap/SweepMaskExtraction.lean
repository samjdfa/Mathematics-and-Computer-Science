import PmrLogGap.SweepShortGraph

namespace PmrLogGap.Boundary

namespace SuffixPath

variable {E V : Type*} [DecidableEq E] [DecidableEq V] {l r : E → V} {n : ℕ}

/-- Extract the exact Boolean mask of an arbitrary labelled
edge set on an original or artificial path. -/
noncomputable def mask (P : SuffixPath l r n) (A : Finset E) (i : Fin (n+1)) : Bool :=
  decide (P.edge i∈A)

theorem chosen_mask (P : SuffixPath l r n) (A : Finset E) :
    P.chosen (P.mask A)=A∩P.edges := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_inter.mpr ⟨of_decide_eq_true (Finset.mem_filter.mp hi).2,
      Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  · intro h
    obtain ⟨he,hp⟩ := Finset.mem_inter.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true he⟩,rfl⟩

variable [Fintype E]

theorem interior_incidence_exact (P : SuffixPath l r n) (m : Fin (n+1) → Bool) (i : Fin n) :
    (incident l r (P.chosen m) (P.vertex i.castSucc.succ)).card =
      (if m i.castSucc then 1 else 0)+(if m i.succ then 1 else 0) := by
  classical
  rw [P.incident_chosen_vertex,Finset.card_map]
  let R := fun j : Fin (n+1) => m j=true ∧ (j.castSucc=i.castSucc.succ ∨ j.succ=i.castSucc.succ)
  let A : Finset (Fin (n+1)) := if m i.castSucc then {i.castSucc} else ∅
  let B : Finset (Fin (n+1)) := if m i.succ then {i.succ} else ∅
  have hne : i.castSucc≠i.succ := by
    intro h
    have hh := congrArg Fin.val h
    change i.val=i.val+1 at hh
    omega
  have he (j : Fin (n+1)) :
      j.castSucc=i.castSucc.succ ∨ j.succ=i.castSucc.succ ↔ j=i.castSucc ∨ j=i.succ := by
    constructor
    · rintro (h|h)
      · exact Or.inr (Fin.ext (congrArg Fin.val h))
      · exact Or.inl (Fin.ext (by have hh := congrArg Fin.val h; change j.val+1=i.val+1 at hh; omega))
    · rintro (rfl|rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hAB : Finset.univ.filter R=A∪B := by
    ext j
    simp only [R,Finset.mem_filter,Finset.mem_univ,true_and,he,Finset.mem_union]
    cases h₀ : m i.castSucc <;> cases h₁ : m i.succ <;>
      simp only [A,B,h₀,h₁,if_true,if_false,Bool.false_eq_true,Finset.mem_empty,
        Finset.mem_singleton,false_or,or_false] <;>
      constructor <;> intro h
    all_goals first | tauto | rcases h with ⟨hm,rfl|rfl⟩ <;> simp_all
    all_goals first | rintro rfl <;> simp_all | rcases h with rfl|rfl <;> simp_all
  have hD : Disjoint A B := by
    cases m i.castSucc <;> cases m i.succ <;> simp_all [A,B,Finset.disjoint_singleton]
  change (Finset.univ.filter R).card=_
  rw [hAB,Finset.card_union_of_disjoint hD]
  cases m i.castSucc <;> cases m i.succ <;> simp [A,B]

/-- Unit coverage at every genuine path interior forces the
matched edges to alternate. -/
theorem pathCover_of_degree (P : SuffixPath l r n) (m : Fin (n+1) → Bool)
    (h : ∀ i : Fin n, (incident l r (P.chosen m) (P.vertex i.castSucc.succ)).card=1) :
    PathCover m := by
  intro i
  have hI := h i
  rw [P.interior_incidence_exact] at hI
  cases h₀ : m i.castSucc <;> cases h₁ : m i.succ <;> simp_all

end SuffixPath

variable {E V I : Type*} [DecidableEq E] [Fintype E] [DecidableEq V] [DecidableEq I] [Fintype I]

theorem pathSelections_mask (l r : E → V) (n : I → ℕ) (P : ∀ i, SuffixPath l r (n i))
    (A : Finset E) :
    pathSelections l r Finset.univ n P (fun i => (P i).mask A) =
      A∩Finset.univ.biUnion (fun i => (P i).edges) := by
  classical
  ext e
  simp only [pathSelections,Finset.mem_biUnion,SuffixPath.chosen_mask,Finset.mem_inter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,ha,he⟩
    exact ⟨ha,i,he⟩
  · rintro ⟨ha,i,he⟩
    exact ⟨i,ha,he⟩

/-- The recursively returned matching splits into its original
outside edges and the extracted masks. All kept path interiors
have a unit degree and cannot use an outside edge, so the masks
satisfy the exact alternating path condition. -/
theorem extract_short_path_covers (l r : E → V) (n : I → ℕ)
    (P : ∀ i, SuffixPath l r (n i)) (A outside : Finset E)
    (hSub : A⊆outside∪Finset.univ.biUnion (fun i => (P i).edges))
    (hD : Pairwise (fun i j => Disjoint (Set.range (P i).vertex) (Set.range (P j).vertex)))
    (hOut : ∀ i x, (P i).Interior x → incident l r outside x=∅)
    (hDeg : ∀ i x, (P i).Interior x → (incident l r A x).card=1) :
    A=(A∩outside)∪pathSelections l r Finset.univ n P (fun i => (P i).mask A) ∧
      ∀ i, PathCover ((P i).mask A) := by
  classical
  constructor
  · rw [pathSelections_mask]
    ext e
    have h := @hSub e
    simp only [Finset.mem_union,Finset.mem_inter] at h ⊢
    tauto
  · intro i
    apply (P i).pathCover_of_degree
    intro j
    let x := (P i).vertex j.castSucc.succ
    have hx : (P i).Interior x := ⟨j.castSucc.succ,by simp,by have := j.isLt; simp; omega,rfl⟩
    have hEq : incident l r A x=incident l r ((P i).chosen ((P i).mask A)) x := by
      ext e
      simp only [incident,SuffixPath.chosen_mask,Finset.mem_filter,Finset.mem_inter]
      constructor
      · rintro ⟨he,ht⟩
        refine ⟨⟨he,?_⟩,ht⟩
        rcases Finset.mem_union.mp (hSub he) with hout|hpath
        · have hMem : e∈incident l r outside x := Finset.mem_filter.mpr ⟨hout,ht⟩
          rw [hOut i x hx] at hMem
          exact (Finset.notMem_empty _ hMem).elim
        · obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hpath
          by_cases h : k=i
          · exact h ▸ hk
          · obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hk
            have hK : x∈Set.range (P k).vertex := (((P k).touches_edge t x).mp ht).elim
              (fun he => ⟨t.castSucc,he⟩) (fun he => ⟨t.succ,he⟩)
            exact (Set.disjoint_left.mp (hD h) hK ⟨_,rfl⟩).elim
      · exact fun ⟨⟨he,_⟩,ht⟩ => ⟨he,ht⟩
    rw [← hEq]
    exact hDeg i x hx

end PmrLogGap.Boundary
