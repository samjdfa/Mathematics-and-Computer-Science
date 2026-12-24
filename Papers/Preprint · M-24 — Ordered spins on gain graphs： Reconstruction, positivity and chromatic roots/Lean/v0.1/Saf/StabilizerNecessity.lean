import Saf.NegativeBlockWitness

open scoped BigOperators
open Polynomial

namespace Saf.Articulation

variable {G Q : Type} [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

noncomputable def movedSpinSet (A : RightAction G Q) (S : Finset G) : Finset Q := by
  classical
  exact Finset.univ.filter (fun x => x∈movedFor A (↑S : Set G))

@[simp] theorem mem_movedSpinSet (A : RightAction G Q) (S : Finset G) (x : Q) :
    x∈movedSpinSet A S ↔ x∈movedFor A (↑S : Set G) := by simp [movedSpinSet]

theorem incomparable_stabilizers_negative (useDijoins : Bool) (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (x y : Q)
    (hxy : ¬ pointStabilizer A x≤pointStabilizer A y)
    (hyx : ¬ pointStabilizer A y≤pointStabilizer A x) (z : ℝ) (hz : 0<z) (hz' : z<1) :
    ∃ D : RootedBlockGraph G,
      eval₂ (Rat.castHom ℝ) (-z) (if useDijoins then negativeF A D.digraph else negativeC A D.digraph)<0 := by
  classical
  obtain ⟨g,hg,hg'⟩ : ∃ g, g∈pointStabilizer A x ∧ g∉pointStabilizer A y := by
    by_contra hn
    push_neg at hn
    exact hxy hn
  obtain ⟨h,hh,hh'⟩ : ∃ h, h∈pointStabilizer A y ∧ h∉pointStabilizer A x := by
    by_contra hn
    push_neg at hn
    exact hyx hn
  let S : Finset G := {g*h}
  let U (b : Bool) : Finset G := if b then S∪{h} else S∪{g}
  let W := movedSpinSet A S
  let Y (b : Bool) := movedSpinSet A (U b)
  have hW (q : Q) : q∈W ↔ q∈movedFor A ({g*h} : Set G) := by simp [W,S]
  have hY₀ (q : Q) : q∈Y false ↔
      q∈movedFor A ({g*h} : Set G)∩movedFor A ({g} : Set G) := by
    simp [Y,U,S,Finset.coe_union,movedFor_union]
  have hY₁ (q : Q) : q∈Y true ↔
      q∈movedFor A ({g*h} : Set G)∩movedFor A ({h} : Set G) := by
    simp [Y,U,S,Finset.coe_union,movedFor_union]
  have hSub (i : Bool) : Y i⊆W := by
    intro q hq
    cases i
    · exact (hW q).mpr ((hY₀ q).mp hq).1
    · exact (hW q).mpr ((hY₁ q).mp hq).1
  obtain ⟨hx,hy,hd⟩ := incomparable_stabilizer_marks A x y g h hg hg' hh hh'
  have hU₀ : (W \ Y false).Nonempty :=
    ⟨x,Finset.mem_sdiff.mpr ⟨(hW _).mpr hx.1,fun h => hx.2 ((hY₀ _).mp h)⟩⟩
  have hU₁ : (W \ Y true).Nonempty :=
    ⟨y,Finset.mem_sdiff.mpr ⟨(hW _).mpr hy.1,fun h => hy.2 ((hY₁ _).mp h)⟩⟩
  have hDis : Disjoint (W \ Y false) (W \ Y true) := by
    apply Finset.disjoint_left.mpr
    intro q h₀ h₁
    obtain ⟨hq₀,hn₀⟩ := Finset.mem_sdiff.mp h₀
    obtain ⟨hq₁,hn₁⟩ := Finset.mem_sdiff.mp h₁
    exact Set.disjoint_left.mp hd ⟨(hW _).mp hq₀,fun h => hn₀ ((hY₀ _).mpr h)⟩
      ⟨(hW _).mp hq₁,fun h => hn₁ ((hY₁ _).mpr h)⟩
  have hNeg := (mark_two_arm_negative W (Y false) (Y true) (hSub false) (hSub true) hDis hU₀ hU₁).2
  refine finite_mark_test_graph useDijoins A hAnti z hz hz' S U W Y
    ⟨x,(hW _).mpr hx.1⟩ hSub (mem_movedSpinSet A S) (fun i => mem_movedSpinSet A (U i)) ?_
  simpa only [Fintype.prod_bool] using hNeg

variable [Fintype G]

noncomputable def outsideSubgroup (H : Subgroup G) : Finset G := by
  classical
  exact Finset.univ.filter (fun g => g∉H)

noncomputable def stabilizerPrefixSpins (A : RightAction G Q) (H : Subgroup G) : Finset Q :=
  movedSpinSet A (outsideSubgroup H)

theorem mem_stabilizerPrefixSpins (A : RightAction G Q) (H : Subgroup G) (x : Q) :
    x∈stabilizerPrefixSpins A H ↔ pointStabilizer A x≤H := by
  have h : (↑(outsideSubgroup H) : Set G)=(↑H : Set G)ᶜ := by
    classical
    ext g
    simp [outsideSubgroup]
  rw [stabilizerPrefixSpins,mem_movedSpinSet,h,movedFor_stabilizer_prefix]
  rfl

theorem failed_stabilizer_mass_negative (useDijoins : Bool) (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (H K : Subgroup G) (hHK : H≤K)
    (hBelow : spinMass (stabilizerPrefixSpins A H)<spinMass (stabilizerPrefixSpins A K))
    (hFail : spinMass (stabilizerPrefixSpins A K \ stabilizerPrefixSpins A H)<
      spinMass (stabilizerPrefixSpins A H))
    (z : ℝ) (hz : 0<z) (hz' : z<1) :
    ∃ D : RootedBlockGraph G,
      eval₂ (Rat.castHom ℝ) (-z) (if useDijoins then negativeF A D.digraph else negativeC A D.digraph)<0 := by
  classical
  let W := stabilizerPrefixSpins A K
  let Y := stabilizerPrefixSpins A H
  have hSub : Y⊆W := fun x hx => (mem_stabilizerPrefixSpins A K x).mpr
    (((mem_stabilizerPrefixSpins A H x).mp hx).trans hHK)
  have hW : W.Nonempty := by
    by_contra hn
    have h0 : W=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have h1 : Y=∅ := Finset.subset_empty.mp (h0 ▸ hSub)
    change spinMass Y<spinMass W at hBelow
    rw [h0,h1] at hBelow
    exact lt_irrefl _ hBelow
  have hS : (Fintype.card Q:ℝ)>0 := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q)
  have hp : 0<spinMass W := div_pos (by exact_mod_cast Finset.card_pos.mpr hW) hS
  change spinMass (W \ Y)<spinMass Y at hFail
  rw [spinMass_difference Y W hSub] at hFail
  have hHalf : (1/2:ℝ)<spinMass Y/spinMass W := (lt_div_iff₀ hp).mpr (by linarith)
  have hN := mark_three_arm_negative W Y hSub hW hHalf hBelow
  refine finite_mark_test_graph (I := Fin 3) useDijoins A hAnti z hz hz'
    (outsideSubgroup K) (fun _ => outsideSubgroup H) W (fun _ => Y) hW (fun _ => hSub)
    (mem_movedSpinSet _ _) (fun _ => mem_movedSpinSet _ _) ?_
  simpa [Finset.prod_const,Fintype.card_fin] using hN

end Saf.Articulation
