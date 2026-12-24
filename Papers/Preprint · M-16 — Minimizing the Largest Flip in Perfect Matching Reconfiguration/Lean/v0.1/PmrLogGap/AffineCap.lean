import PmrLogGap.AffineBoundaryReverse

open scoped BigOperators

namespace PmrLogGap.Affine.Core

open PmrLogGap.RelativeRoute PmrLogGap.PrivateEar PmrLogGap.NicePath

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

abbrev AffineShore (h : 0<v+q) (ear pad : ℕ) :=
  (Option (Nonterminal (occ := occ) (lit := lit) (g := g) h) ⊕ Fin ear) ⊕ Fin pad

noncomputable def affineOutputAdj (F : Incidence occ lit) (h : 0<v+q) (ear pad : ℕ)
    (attachment : C (g := g)) :
    AffineShore (occ := occ) (lit := lit) (g := g) h ear pad →
      AffineShore (occ := occ) (lit := lit) (g := g) h ear pad → Prop :=
  Pendant.Adj (PrivateEar.Edge (boundaryAdj (g := g) F h) ear) (.inl ((terminalLabels h).symm attachment)) pad

/-- The shortest nice core path determines both the particular
and global caps after the actual private return path and pendant
padding are attached. The output order is exactly n. -/
theorem affine_padded_cap (F : Incidence occ lit) (hq : 0<q)
    (B n : ℕ) (attachment : C (g := g)) (hn : n%2=0) (hB : baseline occ q+3≤2*B)
    (hLarge : Fintype.card (CoreShore occ lit g)≤B)
    (hRoom : Fintype.card (CoreShore occ lit g)≤n/2-B) :
    let h : 0<v+q := by omega
    let m := Fintype.card (CoreShore occ lit g)
    let r := (2*B-baseline occ q)/2
    let pad := n/2-(m+r)
    let out := affineOutputAdj (g := g) F h r pad attachment
    let K := B+g*fewestUnsatisfied (incidenceFormula F)
    2*Fintype.card (AffineShore (occ := occ) (lit := lit) (g := g) h r pad)=n ∧
    ∃ X Y : Perfect out,
      (∀ cap, Ear.CapRoute Cycle cap X Y ↔ K≤cap) ∧
      (∀ cap, (∀ P Q : Perfect out, Ear.CapRoute Cycle cap P Q) ↔ K≤cap) := by
  classical
  let h : 0<v+q := by omega
  let m := Fintype.card (CoreShore occ lit g)
  let d := baseline occ q
  let u := fewestUnsatisfied (incidenceFormula F)
  let K := B+g*u
  let r := (2*B-d)/2
  let pad := n/2-(m+r)
  let adj := boundaryAdj (g := g) F h
  let a : Option (Nonterminal (occ := occ) (lit := lit) (g := g) h) ⊕ Fin r := .inl ((terminalLabels h).symm attachment)
  let out := affineOutputAdj (g := g) F h r pad attachment
  have hm : Fintype.card (Option (Nonterminal (occ := occ) (lit := lit) (g := g) h))=m :=
    Fintype.card_congr (terminalLabels h)
  have hd : d%2=1 := by dsimp [d,baseline]; omega
  obtain ⟨hr,_,hOrder,hParam⟩ := affine_return_parameters m d B n g u hd hB hLarge hn hRoom
  obtain ⟨hk,⟨P⟩,hMin⟩ := affine_nice_path_minimum (g := g) F hq
  let k := (d+2*g*u)/2
  have hk' : 2*k+1=d+2*g*u := hk
  obtain ⟨hKbound,hK⟩ := hParam k hk'
  let k₀ := halfWire occ q g-1
  have hSkipLength :
      2*k₀+1=baseline occ q+2*g*((Finset.univ : Finset (Fin q)).filter
        (fun j => (none : Option (Fin (lit j)))=none)).card := by
    have hWire := baseline_odd occ hq g
    have hHalf : 0<halfWire occ q g := by unfold halfWire; omega
    simp [k₀]
    omega
  obtain ⟨Q₀,hStart,hEnd,⟨QCover⟩⟩ := prescribed_compatible_path (g := g) F h
    (fun _ => false) (fun _ => none) (by simp)
  rw [← hSkipLength] at Q₀ hStart hEnd QCover
  obtain ⟨Q⟩ := nicePath_of_track F h k₀ Q₀ hStart hEnd QCover
  obtain ⟨M,hM⟩ := NicePath.matchings_of_path Q
  let x := (PrivateEar.liftFull (r := r) Q.completed).actual
  let y := (PrivateEar.liftInterior hr M).actual
  let X := Pendant.lift a pad x
  let Y := Pendant.lift a pad y
  have hX : ¬ UsesEnds (fromActual x) := liftFull_pattern Q.completed
  have hY : UsesEnds (fromActual y) := liftInterior_pattern hr M
  have hLarge' : Fintype.card (Option (Nonterminal (occ := occ) (lit := lit) (g := g) h)) ≤ r+1+k := by
    rw [hm]
    exact hKbound
  obtain ⟨hAll,hPair⟩ := ear_value hr k P hMin hLarge'
  have hCap (cap : ℕ) : Ear.CapRoute Cycle cap X Y ↔ K≤cap := by
    rw [← hK]
    exact (Pendant.padding_preserves_cap a pad cap x y).trans
      (hPair x y (by simp [hX,hY]) cap)
  refine ⟨?_,X,Y,hCap,?_⟩
  · simp only [AffineShore,Fintype.card_sum,Fintype.card_fin,hm]
    exact hOrder
  · intro cap
    constructor
    · exact fun h => (hCap cap).mp (h X Y)
    · intro hCap' P Q
      rw [← Pendant.lift_restrict P,← Pendant.lift_restrict Q]
      exact (Pendant.padding_preserves_cap a pad cap _ _).mpr
        (Ear.cap_mono (hK ▸ hCap') (hAll _ _))

/-- The quadratic size reserve with an explicit absolute constant
implies all the exact order and return-path conditions. -/
theorem affine_size_reserve (F : Incidence occ lit) (hq : 0<q)
    (B n : ℕ)
    (h : 24*(v+q+occurrenceCount occ)^2*(1+g)≤min B (n/2-B)) :
    baseline occ q+3≤2*B ∧
      Fintype.card (CoreShore occ lit g)≤B ∧ Fintype.card (CoreShore occ lit g)≤n/2-B := by
  have hSum : (∑ j, lit j)=occurrenceCount occ := by
    have he := Fintype.card_congr F.positions
    simpa [Occurrence,occurrenceCount,Fintype.card_sigma] using he
  have hSize := core_size_bound occ lit g (by omega) hSum
  have hB := h.trans (min_le_left _ _)
  have hN := h.trans (min_le_right _ _)
  refine ⟨?_,hSize.trans hB,hSize.trans hN⟩
  let S := v+q+occurrenceCount occ
  have hS : 1≤S := by dsimp [S]; omega
  have hD : baseline occ q+3≤4*S+2 := by
    have := variablePairs_bound occ
    dsimp [baseline,S]
    omega
  have hSquare : S≤S^2 := by nlinarith
  have hGrowth : 24*S^2≤24*S^2*(1+g) := by nlinarith
  change 24*S^2*(1+g)≤B at hB
  omega

end PmrLogGap.Affine.Core
