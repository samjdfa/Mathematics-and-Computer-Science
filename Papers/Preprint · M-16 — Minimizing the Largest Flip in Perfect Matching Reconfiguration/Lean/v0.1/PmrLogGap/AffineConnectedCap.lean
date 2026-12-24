import PmrLogGap.AffineCoreDegree

namespace PmrLogGap.Affine.Core

open PmrLogGap.RelativeRoute

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

/-- The exact affine threshold on the prescribed connected,
simple bipartite output with maximum degree five. Its padded
attachment is the first internal right vertex on an actual wire. -/
theorem affine_connected_cap (F : Incidence occ lit) (hq : 0<q)
    (hLit : ∀ j : Fin q, 1≤lit j ∧ lit j≤3) (B n : ℕ) (hn : n%2=0)
    (hReserve : 24*(v+q+occurrenceCount occ)^2*(1+g)≤min B (n/2-B)) :
    let h : 0<v+q := by omega
    let m := Fintype.card (CoreShore occ lit g)
    let r := (2*B-baseline occ q)/2
    let pad := n/2-(m+r)
    ∃ attachment : C (g := g),
      (∃ (a : Occurrence lit) (t : Fin 4) (i : Fin (halfWire occ q g)), attachment=wirePair a t i) ∧
      let out := affineOutputAdj F h r pad attachment
      2*Fintype.card (AffineShore (occ := occ) (lit := lit) (g := g) h r pad)=n ∧
      BipartiteReach.Connected out ∧ BipartiteReach.BoundedDegree out 5 ∧
      ∃ X Y : Perfect out,
        (∀ cap, Ear.CapRoute Cycle cap X Y ↔ B+g*fewestUnsatisfied (incidenceFormula F)≤cap) ∧
        (∀ cap, (∀ P Q : Perfect out, Ear.CapRoute Cycle cap P Q) ↔
          B+g*fewestUnsatisfied (incidenceFormula F)≤cap) := by
  let j : Fin q := ⟨0,hq⟩
  let a : Occurrence lit := ⟨j,⟨0,(hLit j).1⟩⟩
  let h : 0<v+q := by omega
  let i : Fin (halfWire occ q g) := ⟨0,by unfold halfWire; omega⟩
  let x : C (g := g) := wirePair a 0 i
  obtain ⟨hB,hLarge,hRoom⟩ := affine_size_reserve F hq B n hReserve
  obtain ⟨hOrder,X,Y,hPair,hGlobal⟩ := affine_padded_cap F hq B n x hn hB hLarge hRoom
  refine ⟨x,⟨a,0,i,rfl⟩,hOrder,?_ ,?_ ,X,Y,hPair,hGlobal⟩
  · exact affine_output_connected F hq h _ _ x
  · exact affine_output_degree F (fun j => (hLit j).2) h a 0 i _ _

/-- For a positive penalty the base cap is feasible precisely
when the encoded formula is satisfiable. Each additional
unsatisfied clause increments both exact caps by the penalty. -/
theorem affine_cap_sat_iff {F : Incidence occ lit} {U : Type*} [Fintype U]
    {adj : U → U → Prop} (B : ℕ) (hg : 0<g) (X Y : Perfect adj)
    (hCap : ∀ cap, Ear.CapRoute Cycle cap X Y ↔ B+g*fewestUnsatisfied (incidenceFormula F)≤cap) :
    Ear.CapRoute Cycle B X Y ↔ ∃ truth : Fin v → Bool, ∀ j, Satisfies (incidenceFormula F) truth j := by
  classical
  rw [hCap]
  constructor
  · intro h
    have hProd : g*fewestUnsatisfied (incidenceFormula F)=0 := by omega
    have hU : fewestUnsatisfied (incidenceFormula F)=0 := (mul_eq_zero.mp hProd).resolve_left hg.ne'
    obtain ⟨a,ha⟩ := fewestUnsatisfied_attained (incidenceFormula F)
    refine ⟨a,fun j => ?_⟩
    by_contra hn
    have hCard : 0<unsatisfied (incidenceFormula F) a :=
      Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
    omega
  · rintro ⟨a,ha⟩
    have hU : unsatisfied (incidenceFormula F) a=0 := by simp [unsatisfied,ha]
    have hMin : fewestUnsatisfied (incidenceFormula F)≤unsatisfied (incidenceFormula F) a :=
      fewestUnsatisfied_le (incidenceFormula F) a
    have he : fewestUnsatisfied (incidenceFormula F)=0 := by omega
    simp [he]

end PmrLogGap.Affine.Core
