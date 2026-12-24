import Saf.TerminalTransfer

open scoped BigOperators

namespace Saf.Articulation

variable {G Q : Type*} [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

def identityEdge (G : Type*) [Group G] : GainDigraph Bool Unit G where
  tail _ := false
  head _ := true
  gain _ := 1

private theorem identityEdge_full_components :
    componentsCard (identityEdge G) (Finset.univ : Finset Unit)=1 := by
  have hOne : (Finset.univ : Finset Unit)=insert () ∅ := by ext x; cases x; simp
  have hn : ¬ (componentSetoid (identityEdge G) (↑(∅:Finset Unit))).r false true := by
    intro h
    have ht : Ties (identityEdge G) (↑(∅:Finset Unit)) (id : Bool → Bool) := by simp [Ties]
    have hh := ht.component_constant h
    contradiction
  have h := card_insert_component (identityEdge G) ∅ () hn
  rw [componentsCard_empty] at h
  have hB : Fintype.card Bool=2 := by decide
  rw [hB] at h
  rw [hOne]
  omega

private theorem bridge_empty_spins (A : RightAction G Q) (s : Q) (f : Q → ℝ) :
    (∑ a∈conditionalSuccessful A (identityEdge G) ∅ false s, f (a true))=∑ q, f q := by
  classical
  let extend (q : Q) : Bool → Q | false => s | true => q
  have he : conditionalSuccessful A (identityEdge G) ∅ false s=
      (Finset.univ : Finset Q).image extend := by
    ext a
    rw [mem_conditional A (identityEdge G),Finset.mem_image]
    simp only [Finset.notMem_empty,IsEmpty.forall_iff,true_and,Finset.mem_univ]
    exact ⟨fun h => ⟨a true,funext (fun z => by cases z <;> simp [extend,h])⟩,
      fun ⟨q,h⟩ => by rw [← h]; rfl⟩
  rw [he,Finset.sum_image (fun x _ y _ h => congrFun h true)]
  rfl

private theorem bridge_full_spins (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (s : Q) (f : Q → ℝ) :
    (∑ a∈conditionalSuccessful A (identityEdge G) Finset.univ false s, f (a true))=f s := by
  classical
  have he : conditionalSuccessful A (identityEdge G) Finset.univ false s={fun _ => s} := by
    ext a
    rw [mem_conditional A (identityEdge G),Finset.mem_singleton]
    constructor
    · rintro ⟨h,hs⟩
      have ht := h () (Finset.mem_univ _)
      have ht' : s≤a true := by simpa [identityEdge,A.act_one,hs] using ht
      funext j
      cases j
      · exact hs
      · exact (hAnti _ _ ht').symm
    · rintro rfl
      exact ⟨fun _ _ => by simp [identityEdge,A.act_one],rfl⟩
  simp [he]

theorem identity_edge_operator (A : RightAction G Q) (hAnti : ∀ x y : Q, x≤y → x=y)
    (s : Q) (z : ℝ) (f : Q → ℝ) :
    terminalValue false A (identityEdge G) false true s z f=f s-z*uniformMean f := by
  classical
  have hSet : selections false (identityEdge G)={∅,Finset.univ} := by
    ext J
    have hCases : J=∅ ∨ J=Finset.univ := by
      by_cases h : ()∈J
      · exact Or.inr (Finset.eq_univ_of_forall (fun v => by cases v; exact h))
      · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr (fun v => by cases v; exact h))
    simp [selections,hCases]
  have hCard : Fintype.card Bool=2 := by decide
  have hu : (Finset.univ : Finset Unit).card=1 := by simp
  rw [terminalValue,hSet,Finset.sum_insert (by simp : (∅:Finset Unit)∉{Finset.univ}),Finset.sum_singleton]
  unfold terminalTerm conditionalScale uniformMean
  dsimp only
  rw [bridge_empty_spins,bridge_full_spins A hAnti,
    identityEdge_full_components,componentsCard_empty,hCard,hu]
  norm_num
  ring

open Saf.MarkedSquare
open Saf.MarkedSquare.Vertex Saf.MarkedSquare.Edge

variable [LinearOrder Edge]

private theorem square_constant_assignment (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (J : Finset Edge) (m : Edge)
    (hJ : ∀ e, e≠m → e∈J) (s : Q) :
    conditionalSuccessful A (square (1:G)) J left s={fun _ => s} := by
  classical
  ext q
  rw [mem_conditional A (square (1:G)),Finset.mem_singleton]
  constructor
  · rintro ⟨h,hLeft⟩
    have hE (e : Edge) (he : e≠m) : q ((square (1:G)).tail e)=q ((square (1:G)).head e) := by
      apply hAnti
      simpa [square,A.act_one] using h e (hJ e he)
    have hm₁ : ∀ h : a≠m, q source=q left := hE a
    have hm₂ : ∀ h : b≠m, q left=q sink := hE b
    have hm₃ : ∀ h : c≠m, q source=q right := hE c
    have hm₄ : ∀ h : d≠m, q right=q sink := hE d
    have hAll : q source=s ∧ q right=s ∧ q sink=s := by
      cases m with
      | a =>
        have ht := (hm₂ (by decide)).symm.trans hLeft
        have hr := (hm₄ (by decide)).trans ht
        exact ⟨(hm₃ (by decide)).trans hr,hr,ht⟩
      | b =>
        have hs := (hm₁ (by decide)).trans hLeft
        have hr := (hm₃ (by decide)).symm.trans hs
        exact ⟨hs,hr,(hm₄ (by decide)).symm.trans hr⟩
      | c =>
        have hs := (hm₁ (by decide)).trans hLeft
        have ht := (hm₂ (by decide)).symm.trans hLeft
        exact ⟨hs,(hm₄ (by decide)).trans ht,ht⟩
      | d =>
        have hs := (hm₁ (by decide)).trans hLeft
        exact ⟨hs,(hm₃ (by decide)).symm.trans hs,(hm₂ (by decide)).symm.trans hLeft⟩
    funext v
    cases v
    · exact hAll.1
    · exact hLeft
    · exact hAll.2.1
    · exact hAll.2.2
  · rintro rfl
    exact ⟨fun e _ => by cases e <;> simp [square,A.act_one],rfl⟩

private theorem identity_square_tree_term (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (J : Finset Edge) (m : Edge) (hm : m∉J)
    (hJ : ∀ e, e≠m → e∈J) (s : Q) (z : ℝ) (f : Q → ℝ) :
    terminalTerm A (square (1:G)) left right s z J f=f s := by
  have hne : J≠Finset.univ := fun h => hm (h ▸ Finset.mem_univ m)
  have hEq : J=(Finset.univ : Finset Edge).erase m := by
    ext e
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    exact ⟨fun he heq => hm (heq ▸ he),hJ e⟩
  have hCard : J.card=3 := by
    rw [hEq,Finset.card_erase_of_mem (Finset.mem_univ m),Finset.card_univ,edge_card]
  have hc := forest_card_rank (square (1:G)) J (forest_of_proper 1 J hne)
  rw [vertex_card,hCard] at hc
  have hC : componentsCard (square (1:G)) J=1 := by omega
  unfold terminalTerm conditionalScale
  dsimp only
  rw [square_constant_assignment A hAnti J m hJ,hC,hCard,vertex_card]
  simp

private theorem identity_square_full_term (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (s : Q) (z : ℝ) (f : Q → ℝ) :
    terminalTerm A (square (1:G)) left right s z Finset.univ f= -f s := by
  unfold terminalTerm conditionalScale
  dsimp only
  rw [square_constant_assignment A hAnti Finset.univ a (fun _ _ => Finset.mem_univ _),
    full_components,Finset.card_univ,edge_card,vertex_card]
  norm_num

private def pathSpin (long : Bool) (s q : Q) : Vertex → Q
  | left => s
  | right => q
  | source | sink => if long then s else q

private def pathSelection (long : Bool) : Finset Edge :=
  if long then {a,b} else {c,d}

private theorem identity_square_path_assignments (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (long : Bool) (s : Q) :
    conditionalSuccessful A (square (1:G)) (pathSelection long) left s=
      (Finset.univ : Finset Q).image (pathSpin long s) := by
  classical
  ext q
  rw [mem_conditional A (square (1:G)),Finset.mem_image]
  simp only [Finset.mem_univ,true_and]
  constructor
  · rintro ⟨he,hs⟩
    have ht (e) (h) : q ((square (1:G)).tail e)=q ((square (1:G)).head e) := by
      exact hAnti _ _ (by cases e <;> simpa [square,A.act_one] using he e h)
    refine ⟨q right,?_⟩
    funext v
    cases long
    · have h₁ : q source=q right := ht c (by simp [pathSelection])
      have h₂ : q right=q sink := ht d (by simp [pathSelection])
      cases v <;> simp [pathSpin,h₁,h₂,hs]
    · have h₁ : q source=s := (ht a (by simp [pathSelection])).trans hs
      have h₂ : q sink=s := (ht b (by simp [pathSelection])).symm.trans hs
      cases v <;> simp [pathSpin,h₁,h₂,hs]
  · rintro ⟨x,rfl⟩
    refine ⟨?_,rfl⟩
    intro e he
    cases long <;> cases e <;> simp_all [pathSelection,pathSpin,square,A.act_one]

private theorem identity_square_path_term (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (long : Bool) (s : Q) (z : ℝ) (f : Q → ℝ) :
    terminalTerm A (square (1:G)) left right s z (pathSelection long) f=-z*uniformMean f := by
  have hCard : (pathSelection long).card=2 := by cases long <;> decide
  have hNe : pathSelection long≠(Finset.univ:Finset Edge) := by
    intro h
    rw [h,Finset.card_univ,edge_card] at hCard
    omega
  have h := forest_card_rank (square (1:G)) _ (forest_of_proper 1 _ hNe)
  rw [hCard,vertex_card] at h
  have hc : componentsCard (square (1:G)) (pathSelection long)=2 := by omega
  unfold terminalTerm conditionalScale uniformMean
  dsimp only
  rw [hc,vertex_card,hCard,identity_square_path_assignments A hAnti,
    Finset.sum_image (fun x _ y _ he => congrFun he right)]
  norm_num [pathSpin]
  ring

theorem identity_square_operator (A : RightAction G Q) (hAnti : ∀ x y : Q, x≤y → x=y)
    (s : Q) (z : ℝ) (f : Q → ℝ) :
    terminalValue true A (square (1:G)) left right s z f=3*f s-2*z*uniformMean f := by
  classical
  have hSel : selections true (square (1:G))=dijoinSelections := by
    ext J
    simpa [selections] using (selections_exact (1:G) J).symm
  have hL := identity_square_path_term A hAnti true s z f
  have hR := identity_square_path_term A hAnti false s z f
  simp only [pathSelection,Bool.false_eq_true,if_false,if_true] at hL hR
  have h₁ := identity_square_tree_term A hAnti {a,b,c} d (by simp) (by intro e; cases e <;> simp) s z f
  have h₂ := identity_square_tree_term A hAnti {a,b,d} c (by simp) (by intro e; cases e <;> simp) s z f
  have h₃ := identity_square_tree_term A hAnti {a,c,d} b (by simp) (by intro e; cases e <;> simp) s z f
  have h₄ := identity_square_tree_term A hAnti {b,c,d} a (by simp) (by intro e; cases e <;> simp) s z f
  have hFull := identity_square_full_term A hAnti s z f
  rw [edge_univ] at hFull
  rw [terminalValue,hSel,dijoinSelections]
  simp [Finset.sum_insert,hL,hR,h₁,h₂,h₃,h₄,hFull]
  ring

end Saf.Articulation
