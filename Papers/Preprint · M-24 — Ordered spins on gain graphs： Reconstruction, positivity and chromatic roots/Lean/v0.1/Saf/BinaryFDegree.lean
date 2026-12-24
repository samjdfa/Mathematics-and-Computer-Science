import Saf.BinaryFRate

namespace Saf.OrderedWitness

open FVertex FArc

private def coreIncident (v : FVertex) : Finset FArc :=
  Finset.univ.filter (fun e => (fCore Unit).tail e=v ∨ (fCore Unit).head e=v)

private def coreSites (v : FVertex) : Finset FSite :=
  Finset.univ.filter (fun b => fSiteRoot b=v)

private theorem coreIncident_bound (v : FVertex) :
    (coreIncident v).card+(coreSites v).card≤3 := by
  cases v <;> decide

theorem binaryF_degree_three (G : Type*) [Group G] (h : ℕ) (v : BinaryFVertex h) :
    (Finset.univ.filter (fun e =>
      (binaryFGraph G h).tail e=v ∨ (binaryFGraph G h).head e=v)).card≤3 := by
  classical
  let D := binaryFGraph G h
  cases v with
  | inl v =>
    let emb₀ : FArc ↪ BinaryFEdge h := ⟨Sum.inl,Sum.inl_injective⟩
    let emb₁ : FSite ↪ BinaryFEdge h :=
      ⟨fun s => .inr (s,.inl ()),fun _ _ he => congrArg Prod.fst (Sum.inr.inj he)⟩
    have hEq : Finset.univ.filter (fun e => D.tail e=.inl v ∨ D.head e=.inl v) =
        (coreIncident v).map emb₀∪(coreSites v).map emb₁ := by
      ext e
      rcases e with (e|⟨⟨b,c⟩,(_|e)⟩)
      · cases e <;> simp [D,binaryFGraph,coreIncident,fCore,emb₀,emb₁,Finset.mem_map]
      · cases b <;> cases c <;> simp [D,binaryFGraph,coreSites,fSiteRoot,emb₀,emb₁,Finset.mem_map]
      · simp [D,binaryFGraph,emb₀,emb₁,Finset.mem_map]
    change (Finset.univ.filter (fun e => D.tail e=.inl v ∨ D.head e=.inl v)).card≤3
    rw [hEq]
    exact (Finset.card_union_le _ _).trans (by simpa using coreIncident_bound v)
  | inr v =>
    obtain ⟨site,x⟩ := v
    let L := Finset.univ.filter (fun e => binaryLower h e=x)
    let U := Finset.univ.filter (fun e => binaryUpper h e=x)
    let emb : BinaryEdge h ↪ BinaryFEdge h :=
      ⟨fun e => .inr (site,.inr e),fun _ _ he => Sum.inr.inj (congrArg Prod.snd (Sum.inr.inj he))⟩
    let bridge : Finset (BinaryFEdge h) := if x=binaryRoot h then {.inr (site,.inl ())} else ∅
    have hEq : Finset.univ.filter (fun e => D.tail e=.inr (site,x) ∨ D.head e=.inr (site,x)) =
        bridge∪(L∪U).map emb := by
      ext e
      rcases e with (e|⟨t,(_|e)⟩)
      · cases e <;> by_cases hx : x=binaryRoot h <;> simp [D,binaryFGraph,bridge,hx,emb,Finset.mem_map]
      · by_cases he : t=site <;> by_cases hx : x=binaryRoot h
        · subst t
          rcases site with ⟨b,c⟩
          cases b <;> simp [D,binaryFGraph,bridge,emb,Finset.mem_map,hx]
        · subst t
          rcases site with ⟨b,c⟩
          cases b <;> simp [D,binaryFGraph,bridge,emb,Finset.mem_map,hx,hx.symm]
        · rcases t with ⟨b,c⟩
          cases b <;> simp [D,binaryFGraph,bridge,emb,Finset.mem_map,he,hx]
        · rcases t with ⟨b,c⟩
          cases b <;> simp [D,binaryFGraph,bridge,emb,Finset.mem_map,he,hx]
      · by_cases he : t=site
        · subst t
          rcases site with ⟨b,c⟩
          cases b <;> by_cases hx : x=binaryRoot h <;>
            simp [D,binaryFGraph,binaryGraph,L,U,emb,bridge,hx,Finset.mem_map,or_comm]
        · by_cases hx : x=binaryRoot h <;>
            simp [D,binaryFGraph,L,U,emb,bridge,hx,he,Finset.mem_map]
    change (Finset.univ.filter (fun e => D.tail e=.inr (site,x) ∨ D.head e=.inr (site,x))).card≤3
    rw [hEq]
    have hBound := Finset.card_union_le bridge ((L∪U).map emb)
    rw [Finset.card_map] at hBound
    have hTrees := Finset.card_union_le L U
    have hU : U.card≤2 := binary_children_bound h x
    have hL : L.card≤1 := binary_parent_bound h x
    by_cases hx : x=binaryRoot h
    · have hL' : L=∅ := by
        subst x
        exact Finset.eq_empty_iff_forall_notMem.mpr (fun e he =>
          binary_lower_not_root h e (Finset.mem_filter.mp he).2)
      simp [hL',bridge,hx] at hBound
      omega
    · simp [bridge,hx] at hBound
      omega

end Saf.OrderedWitness
