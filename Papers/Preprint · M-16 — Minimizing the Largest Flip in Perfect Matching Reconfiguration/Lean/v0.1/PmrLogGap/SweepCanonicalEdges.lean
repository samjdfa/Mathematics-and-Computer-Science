import PmrLogGap.SweepCanonicalPaths

namespace PmrLogGap.Boundary

variable {E V : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]

theorem suffix_arc_opposite_shores (l r : E → V) (Z : Finset V) (M N : Finset E)
    (side : V → Bool) (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (x y : Z) (h : SuffixArc l r Z M N x y) : side x.val≠side y.val := by
  obtain ⟨e,⟨_,h₀,h₁⟩|⟨_,h₀,h₁⟩⟩ := h
  · rw [← h₀,← h₁,hL,hR]
    decide
  · rw [← h₀,← h₁,hR,hL]
    decide

/-- Label every arc of a canonical path with the actual original
edge realizing that arc. Repeated edge labels would repeat the
source vertex since the membership in one of the two matchings
determines its orientation. -/
theorem marked_path_labelled (l r : E → V) (Z : Finset V) (M N : Finset E)
    (marked : Z → Prop) (x : Z) (P : MarkedDirectedPath (SuffixArc l r Z M N) marked x) :
    ∃ W : SuffixPath l r P.extra, (∀ i, W.vertex i=(P.vertex i).val) ∧
      ∀ i, (W.edge i∈M \ N ∧ l (W.edge i)=W.vertex i.castSucc ∧ r (W.edge i)=W.vertex i.succ) ∨
        (W.edge i∈N \ M ∧ r (W.edge i)=W.vertex i.castSucc ∧ l (W.edge i)=W.vertex i.succ) := by
  classical
  choose e he using P.steps
  have hI : Function.Injective e := by
    intro i j h
    suffices hV : P.vertex i.castSucc=P.vertex j.castSucc by
      exact Fin.ext (congrArg Fin.val (P.vertex.injective hV))
    rcases he i with ⟨hi,hi₀,_⟩|⟨hi,hi₀,_⟩ <;>
      rcases he j with ⟨hj,hj₀,_⟩|⟨hj,hj₀,_⟩
    · exact Subtype.ext (hi₀.symm.trans (congrArg l h |>.trans hj₀))
    · exact ((Finset.mem_sdiff.mp hi).2 (h.symm ▸ (Finset.mem_sdiff.mp hj).1)).elim
    · exact ((Finset.mem_sdiff.mp hj).2 (h ▸ (Finset.mem_sdiff.mp hi).1)).elim
    · exact Subtype.ext (hi₀.symm.trans (congrArg r h |>.trans hj₀))
  let W : SuffixPath l r P.extra :=
    ⟨⟨fun i => (P.vertex i).val,fun _ _ h => P.vertex.injective (Subtype.ext h)⟩,⟨e,hI⟩,
      fun i => (he i).elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩
  exact ⟨W,fun _ => rfl,he⟩

/-- The old restrictions to the labelled path already alternate.
Their selected masks are exactly the intersections with the
original two matching edge sets. -/
theorem marked_path_original_masks (l r : E → V) (M N : Finset E)
    (side : V → Bool) (hL : ∀ e, side (l e)=true) (hR : ∀ e, side (r e)=false)
    (n : ℕ) (W : SuffixPath l r n)
    (hW : ∀ i, (W.edge i∈M \ N ∧ l (W.edge i)=W.vertex i.castSucc ∧ r (W.edge i)=W.vertex i.succ) ∨
      (W.edge i∈N \ M ∧ r (W.edge i)=W.vertex i.castSucc ∧ l (W.edge i)=W.vertex i.succ)) :
    ∃ m n' : Fin (n+1) → Bool,
      PathCover m ∧ PathCover n' ∧ W.chosen m=M∩W.edges ∧ W.chosen n'=N∩W.edges := by
  classical
  let m (i : Fin (n+1)) := decide (W.edge i∈M)
  let n' (i : Fin (n+1)) := decide (W.edge i∈N)
  have hM (i : Fin (n+1)) : m i=side (W.vertex i.castSucc) := by
    rcases hW i with ⟨hh,h,_⟩|⟨hh,h,_⟩
    · simp [m,(Finset.mem_sdiff.mp hh).1,← h,hL]
    · simp [m,(Finset.mem_sdiff.mp hh).2,← h,hR]
  have hN (i : Fin (n+1)) : n' i= !(m i) := by
    rcases hW i with h|h <;> obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp h.1 <;> simp [m,n',ha,hb]
  have hOpp (i : Fin (n+1)) : side (W.vertex i.succ)= !(side (W.vertex i.castSucc)) := by
    rcases hW i with ⟨_,ha,hb⟩|⟨_,ha,hb⟩
    · simp [← ha,← hb,hL,hR]
    · simp [← ha,← hb,hL,hR]
  have hmc : PathCover m := by
    intro i
    rw [hM,hM,← hOpp]
    rfl
  have hnc : PathCover n' := by
    intro i
    rw [hN,hN,hmc]
  have hEq (A : Finset E) :
      W.chosen (fun i => decide (W.edge i∈A))=A∩W.edges := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_inter.mpr ⟨of_decide_eq_true (Finset.mem_filter.mp hi).2,
        Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    · intro he
      obtain ⟨ha,hw⟩ := Finset.mem_inter.mp he
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true ha⟩,rfl⟩
  exact ⟨m,n',hmc,hnc,hEq M,hEq N⟩

/-- Vertex-disjoint paths also have disjoint original edge
inventories, even when the input uses parallel edge labels. -/
theorem suffix_paths_edges_disjoint (l r : E → V) (n k : ℕ)
    (P : SuffixPath l r n) (Q : SuffixPath l r k)
    (h : Disjoint (Set.range P.vertex) (Set.range Q.vertex)) : Disjoint P.edges Q.edges := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hf
  have hP : l (P.edge i)∈Set.range P.vertex := (P.endpoints i).elim
    (fun hi => ⟨i.castSucc,hi.1.symm⟩) (fun hi => ⟨i.succ,hi.2.symm⟩)
  have hQ : l (P.edge i)∈Set.range Q.vertex := (Q.endpoints j).elim
    (fun hi => ⟨j.castSucc,hi.1.symm.trans (congrArg l hj)⟩)
    (fun hi => ⟨j.succ,hi.2.symm.trans (congrArg l hj)⟩)
  exact Set.disjoint_left.mp h hP hQ

end PmrLogGap.Boundary
