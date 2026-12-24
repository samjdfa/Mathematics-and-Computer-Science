import PmrLogGap.AffineExtensionEdgeCount

namespace PmrLogGap.Affine.Core

open BipartiteReach

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

abbrev WireEdge (F : Incidence occ lit) :=
  {p : EdgeLabel (Edge (g := g) F) // onWire (.inl p.val.1) ∨ onWire (.inr p.val.2)}

private theorem halfWire_pos (a : Occurrence lit) : 0<halfWire occ q g := by
  have := a.1.isLt
  unfold halfWire
  omega

private theorem active_edge_has_interior (F : Incidence occ lit) (a : Occurrence lit)
    (t : Fin 4) (i : Fin (halfWire occ q g+1)) :
    onWire (.inl (activeWireLeft F a t i)) ∨ onWire (.inr (activeWireRight F a t i)) := by
  by_cases hi : i.val=0
  · have hI : i.val<halfWire occ q g := hi ▸ halfWire_pos a
    rw [activeWireRight,dif_pos hI]
    exact Or.inr ⟨a,t,_,Or.inr rfl⟩
  · rw [activeWireLeft,dif_neg hi]
    exact Or.inl ⟨a,t,_,Or.inl rfl⟩

private theorem active_edge_label_injective (F : Incidence occ lit)
    (a b : Occurrence lit) (t u : Fin 4) (i j : Fin (halfWire occ q g+1))
    (h : (activeWireLeft F a t i,activeWireRight F a t i)=
        (activeWireLeft F b u j,activeWireRight F b u j)) :
    (a,t,i)=(b,u,j) := by
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  by_cases hi : i.val=0 <;> by_cases hj : j.val=0
  · have hI : i.val<halfWire occ q g := hi ▸ halfWire_pos a
    have hJ : j.val<halfWire occ q g := hj ▸ halfWire_pos b
    rw [activeWireRight,dif_pos hI,activeWireRight,dif_pos hJ] at hr
    have he := wirePair_injective (a,t,_) (b,u,_) hr
    have ha := congrArg Prod.fst he
    have ht := congrArg (fun p : Occurrence lit × Fin 4 × Fin (halfWire occ q g) => p.2.1) he
    rw [ha,ht,Fin.ext (hi.trans hj.symm)]
  · rw [activeWireLeft,dif_pos hi,activeWireLeft,dif_neg hj] at hl
    exact (no_wire_left_endpoint_eq_wire F a b t u _ hl).elim
  · rw [activeWireLeft,dif_neg hi,activeWireLeft,dif_pos hj] at hl
    exact (no_wire_left_endpoint_eq_wire F b a u t _ hl.symm).elim
  · rw [activeWireLeft,dif_neg hi,activeWireLeft,dif_neg hj] at hl
    have he := wirePair_injective (a,t,_) (b,u,_) hl
    have ha := congrArg Prod.fst he
    have ht := congrArg (fun p : Occurrence lit × Fin 4 × Fin (halfWire occ q g) => p.2.1) he
    have hij := congrArg (fun p : Occurrence lit × Fin 4 × Fin (halfWire occ q g) => p.2.2.val) he
    change i.val-1=j.val-1 at hij
    rw [ha,ht,show i=j from Fin.ext (by omega)]

private theorem active_ends_ne (F : Incidence occ lit) (a : Occurrence lit)
    (t : Fin 4) (i : Fin (halfWire occ q g+1)) :
    activeWireLeft F a t i≠activeWireRight F a t i := by
  intro h
  have hHalf := halfWire_pos (occ := occ) (g := g) a
  by_cases h₀ : i.val=0 <;> by_cases hi : i.val<halfWire occ q g
  · rw [activeWireLeft,dif_pos h₀,activeWireRight,dif_pos hi] at h
    exact no_wire_left_endpoint_eq_wire F a a t t _ h
  · omega
  · rw [activeWireLeft,dif_neg h₀,activeWireRight,dif_pos hi] at h
    have he := wirePair_injective (a,t,_) (a,t,_) h
    have he' := congrArg (fun p : Occurrence lit × Fin 4 × Fin (halfWire occ q g) => p.2.2.val) he
    change i.val-1=i.val at he'
    omega
  · rw [activeWireLeft,dif_neg h₀,activeWireRight,dif_neg hi] at h
    exact no_wire_right_endpoint_eq_wire F a a t t _ h.symm

/-- Distinct occurrence/port/index tags enumerate the actual
edges of the subdivided occurrence wires. Each wire has
exactly 2·halfWire+1 edges, including its attachment edges. -/
theorem affine_wire_edge_count (F : Incidence occ lit) :
    Nat.card (WireEdge (g := g) F)=
      (∑ j, lit j)*4*(2*halfWire occ q g+1) := by
  classical
  let T := Occurrence lit × Fin 4 × (Fin (halfWire occ q g+1) ⊕ Fin (halfWire occ q g))
  let f : T → WireEdge F := fun ⟨a,t,i⟩ =>
    match i with
    | .inl j => ⟨⟨(activeWireLeft F a t j,activeWireRight F a t j),activeWire_edge F a t j⟩,
        active_edge_has_interior F a t j⟩
    | .inr j => ⟨⟨(wirePair a t j,wirePair a t j),inactiveWire_edge F a t j⟩,
        Or.inl ⟨a,t,j,Or.inl rfl⟩⟩
  have hInj : Function.Injective f := by
    rintro ⟨a,t,i|i⟩ ⟨b,u,j|j⟩ h
    · have he := active_edge_label_injective F a b t u i j (congrArg (fun x => x.val.val) h)
      cases he
      rfl
    · have he : (activeWireLeft F a t i,activeWireRight F a t i)=(wirePair b u j,wirePair b u j) :=
        congrArg (fun x => x.val.val) h
      exact (active_ends_ne F a t i ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)).elim
    · have he : (wirePair a t i,wirePair a t i)=(activeWireLeft F b u j,activeWireRight F b u j) :=
        congrArg (fun x => x.val.val) h
      exact (active_ends_ne F b u j ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))).elim
    · have he := wirePair_injective (a,t,i) (b,u,j) (congrArg (fun x => x.val.val.1) h)
      cases he
      rfl
  have hSurj : Function.Surjective f := by
    rintro ⟨⟨⟨x,y⟩,he⟩,hWire⟩
    cases he <;>
      simp [onWire,separator,variablePair,clause,skipPair,wirePair] at hWire
    · rename_i a t j hj
      have hJ : (0 : Fin (halfWire occ q g+1)).val<halfWire occ q g := halfWire_pos a
      refine ⟨⟨a,t,.inl 0⟩,Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
      · simp [f,activeWireLeft]
      · simp only [f,activeWireRight,dif_pos hJ]
        exact congrArg (wirePair a t) (Fin.ext hj.symm)
    · rename_i a t j k hk
      rcases hk with rfl|hk
      · exact ⟨⟨a,t,.inr j⟩,rfl⟩
      · let i : Fin (halfWire occ q g+1) := ⟨k.val,by have := k.isLt; omega⟩
        have hN : i.val≠0 := by dsimp [i]; omega
        have hI : i.val<halfWire occ q g := k.isLt
        refine ⟨⟨a,t,.inl i⟩,Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
        · simp only [f,activeWireLeft,dif_neg hN]
          exact congrArg (wirePair a t) (Fin.ext (by dsimp [i]; omega))
        · rw [show (f (a,t,.inl i)).val.val.2=activeWireRight F a t i from rfl,
            activeWireRight,dif_pos hI]
          rfl
    · rename_i a t j hj
      let i := Fin.last (halfWire occ q g)
      have hN : i.val≠0 := (halfWire_pos a).ne'
      have hI : ¬ i.val<halfWire occ q g := by simp [i]
      refine ⟨⟨a,t,.inl i⟩,Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
      · simp only [f,activeWireLeft,dif_neg hN]
        exact congrArg (wirePair a t) (Fin.ext (by dsimp [i]; omega))
      · simp [f,activeWireRight,hI]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hInj,hSurj⟩)]
  rw [Nat.card_prod,Nat.card_prod,Nat.card_sum,Nat.card_fin,Nat.card_fin,Nat.card_fin,
    Nat.card_eq_fintype_card]
  simp only [Occurrence,Fintype.card_sigma,Fintype.card_fin]
  ring

end PmrLogGap.Affine.Core
