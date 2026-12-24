import Saf.ConditionalForest

open scoped BigOperators

namespace Saf.MarkedSquare

inductive Vertex | source | left | right | sink
  deriving DecidableEq, Fintype

inductive Edge | a | b | c | d
  deriving DecidableEq, Fintype

open Vertex Edge

variable {G : Type*} [Group G]

def square (g : G) : GainDigraph Vertex Edge G where
  tail | a | c => source | b => left | d => right
  head | a => left | c => right | b | d => sink
  gain | d => g | _ => 1

theorem vertex_card : Fintype.card Vertex=4 := by decide
theorem edge_card : Fintype.card Edge=4 := by decide

theorem edge_univ : (Finset.univ : Finset Edge)={a,b,c,d} := by
  ext e
  cases e <;> simp

private def directedShore (i j : Bool) : Set Vertex
  | source => True
  | left => i=true
  | right => j=true
  | sink => False

private def leftEdge : Bool → Edge | false => a | true => b
private def rightEdge : Bool → Edge | false => c | true => d

private theorem shore_cross (g : G) (i j : Bool) (e : Edge) :
    ((square g).tail e ∈ directedShore i j ∧ (square g).head e ∉ directedShore i j) ↔
      e=leftEdge i ∨ e=rightEdge j := by
  cases i <;> cases j <;> cases e <;> simp [square,directedShore,leftEdge,rightEdge]

/-- The only minimal dijoins are the two complete directed paths. -/
theorem dijoin_iff (g : G) (J : Set Edge) :
    Dijoin (square g) J ↔ (a∈J ∧ b∈J) ∨ (c∈J ∧ d∈J) := by
  classical
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    obtain ⟨hl,hr⟩ := hn
    have hl' : ∃ i, leftEdge i∉J := by
      by_cases ha : a∈J
      · exact ⟨true,hl ha⟩
      · exact ⟨false,ha⟩
    have hr' : ∃ i, rightEdge i∉J := by
      by_cases hc : c∈J
      · exact ⟨true,hr hc⟩
      · exact ⟨false,hc⟩
    obtain ⟨i,hi⟩ := hl'
    obtain ⟨j,hj⟩ := hr'
    have hCut : DirectedCut (square g) (directedShore i j) := by
      have h := (shore_cross g i j (leftEdge i)).mpr (Or.inl rfl)
      refine ⟨⟨leftEdge i,h⟩,?_⟩
      intro e
      cases e <;> simp [square,directedShore]
    obtain ⟨e,he,ht,hh⟩ := h _ hCut
    exact ((shore_cross g i j e).mp ⟨ht,hh⟩).elim
      (fun H => hi (H ▸ he)) (fun H => hj (H ▸ he))
  · intro h U hU
    by_contra hn
    have same (e : Edge) (he : e∈J) :
        (square g).tail e∈U ↔ (square g).head e∈U :=
      ⟨fun ht => by by_contra hh; exact hn ⟨e,he,ht,hh⟩,hU.2 e⟩
    have hEnds : source∈U ↔ sink∈U := h.elim
      (fun h => (same a h.1).trans (same b h.2))
      (fun h => (same c h.1).trans (same d h.2))
    have hL : left∈U ↔ source∈U := ⟨hU.2 a,fun h => hU.2 b (hEnds.mp h)⟩
    have hR : right∈U ↔ source∈U := ⟨hU.2 c,fun h => hU.2 d (hEnds.mp h)⟩
    have hAll (v : Vertex) : v∈U ↔ source∈U := by
      cases v
      · rfl
      · exact hL
      · exact hR
      · exact hEnds.symm
    obtain ⟨e,ht,hh⟩ := hU.1
    exact hh ((hAll _).mpr ((hAll _).mp ht))

private def vertexIndex : Vertex → ℕ
  | source => 0 | left => 1 | sink => 2 | right => 3

private def edgeIndex : Edge → ℕ
  | a => 1 | b => 2 | c => 0 | d => 3

private def interval (e f : Edge) (x : Vertex) : Prop :=
  min (edgeIndex e) (edgeIndex f)≤vertexIndex x ∧
    vertexIndex x<max (edgeIndex e) (edgeIndex f)

theorem forest_of_proper [LinearOrder Edge] (g : G) (J : Finset Edge)
    (hJ : J≠Finset.univ) : SpanningForest (square g) J := by
  classical
  obtain ⟨f,hf⟩ : ∃ f, f∉J := by
    by_contra hn
    push_neg at hn
    exact hJ (Finset.eq_univ_of_forall hn)
  intro e he hPath
  have hne : e≠f := fun H => hf (H ▸ he)
  have hSame (s : Edge) (hs : s∈J.erase e) :
      interval e f ((square g).tail s) ↔ interval e f ((square g).head s) := by
    have hs₁ := (Finset.mem_erase.mp hs).1
    have hs₂ : s≠f := fun H => hf (H ▸ (Finset.mem_erase.mp hs).2)
    cases e <;> cases f <;> cases s <;> simp_all [interval,edgeIndex,vertexIndex,square]
  have hTies : Ties (square g) (↑(J.erase e)) (interval e f) :=
    fun s hs => propext (hSame s hs)
  have hEq := hTies.component_constant hPath
  have hCross : ¬ (interval e f ((square g).tail e) ↔ interval e f ((square g).head e)) := by
    cases e <;> cases f <;> simp_all [interval,edgeIndex,vertexIndex,square]
  exact hCross (iff_of_eq hEq)

theorem full_components [LinearOrder Edge] (g : G) :
    componentsCard (square g) (Finset.univ : Finset Edge)=1 := by
  let J : Finset Edge := Finset.univ
  let S := componentSetoid (square g) (↑J)
  have step (e : Edge) : S.r ((square g).tail e) ((square g).head e) :=
    Relation.EqvGen.rel _ _ ⟨e,Finset.mem_univ _,rfl,rfl⟩
  have hAll (x : Vertex) : S.r source x := by
    cases x
    · exact S.iseqv.refl _
    · exact step a
    · exact step c
    · exact S.iseqv.trans (step a) (step b)
  let E : Components (square g) (↑J) ≃ Unit :=
    ⟨fun _ => (),fun _ => Quotient.mk _ source,
      fun x => Quotient.inductionOn x (fun v => Quotient.sound (hAll v)),fun _ => rfl⟩
  exact (Fintype.card_congr E).trans (by simp)

def dijoinSelections : Finset (Finset Edge) :=
  {{a,b},{c,d},{a,b,c},{a,b,d},{a,c,d},{b,c,d},{a,b,c,d}}

theorem selections_exact (g : G) (J : Finset Edge) :
    J∈dijoinSelections ↔ Dijoin (square g) (↑J) := by
  rw [dijoin_iff]
  change J∈dijoinSelections ↔ (a∈J ∧ b∈J) ∨ (c∈J ∧ d∈J)
  have hEq (K : Finset Edge) : J=K ↔
      (a∈J ↔ a∈K) ∧ (b∈J ↔ b∈K) ∧ (c∈J ↔ c∈K) ∧ (d∈J ↔ d∈K) := by
    refine ⟨fun h => by subst K; simp,fun h => ?_⟩
    ext e
    cases e
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  by_cases ha : a∈J <;> by_cases hb : b∈J <;> by_cases hc : c∈J <;> by_cases hd : d∈J <;>
    simp [dijoinSelections,hEq,ha,hb,hc,hd]

variable {Q : Type*} [Fintype Q] [Nonempty Q] [PartialOrder Q]

theorem full_spin_iff (A : RightAction G Q) (g : G) (x : Q) (f : Vertex → Q) :
    EqualTransport A (square g) Finset.univ f ∧ f source=x ↔
      (∀ v, f v=x) ∧ A.act x g=x := by
  constructor
  · rintro ⟨h,hs⟩
    have hl : f left=x := by simpa [square,A.act_one,hs,eq_comm] using h a (Finset.mem_univ _)
    have hsink : f sink=x := by simpa [square,A.act_one,hl,eq_comm] using h b (Finset.mem_univ _)
    have hr : f right=x := by simpa [square,A.act_one,hs,eq_comm] using h c (Finset.mem_univ _)
    exact ⟨fun v => by cases v <;> assumption,by simpa [square,hr,hsink] using h d (Finset.mem_univ _)⟩
  · rintro ⟨h,hg⟩
    exact ⟨fun e _ => by cases e <;> simp [square,h,hg,A.act_one],h source⟩

theorem full_conditional_count [LinearOrder Edge] (A : RightAction G Q) (g : G)
    (hAnti : ∀ x y : Q, x≤y → x=y) (x : Q) :
    (conditionalSuccessful A (square g) Finset.univ source x).card=
      if A.act x g=x then 1 else 0 := by
  classical
  have hMem (f : Vertex → Q) : f∈conditionalSuccessful A (square g) Finset.univ source x ↔
      (∀ v, f v=x) ∧ A.act x g=x := by
    rw [← full_spin_iff A g x f]
    simp only [conditionalSuccessful,Finset.mem_filter,successfulSubsets,Finset.mem_univ,true_and]
    apply and_congr_left
    intro _
    exact ⟨fun h e he => hAnti _ _ (by simpa [successOn] using h he),
      fun h e he => by simpa [successOn] using (h e he).le⟩
  by_cases hg : A.act x g=x
  · have H : conditionalSuccessful A (square g) Finset.univ source x={fun _ => x} := by
      ext f
      rw [hMem,Finset.mem_singleton]
      simp only [hg,and_true]
      exact ⟨fun h => funext h,fun h v => congrFun h v⟩
    simp [hg,H]
  · have H : conditionalSuccessful A (square g) Finset.univ source x=∅ := by
      ext f
      simp [hMem,hg]
    simp [hg,H]

/-- Conditioning removes exactly one component normalizer.
Every proper selection has the same coefficient as with trivial gains. -/
noncomputable def squareTerm [LinearOrder Edge] (A : RightAction G Q) (g : G)
    (z : ℝ) (x : Q) (J : Finset Edge) : ℝ :=
  let c := componentsCard (square g) J
  (-1:ℝ)^(3+J.card) * z^(c-1) *
    ((conditionalSuccessful A (square g) J source x).card:ℝ) / (Fintype.card Q:ℝ)^(c-1)

theorem proper_term [LinearOrder Edge] (A : RightAction G Q) (g : G)
    (hAnti : ∀ x y : Q, x≤y → x=y) (z : ℝ) (x : Q) (J : Finset Edge)
    (hJ : J≠Finset.univ) : squareTerm A g z x J=(-z)^(3-J.card) := by
  have hf := forest_of_proper g J hJ
  have hRank := forest_card_rank (square g) J hf
  rw [vertex_card] at hRank
  have hc : componentsCard (square g) J-1=3-J.card := by omega
  have hLt : J.card<4 := by
    rw [← edge_card,← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hJ⟩)
  have hParity : 3+J.card=(3-J.card)+2*J.card := by omega
  have hq : (Fintype.card Q:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold squareTerm
  dsimp only
  rw [conditional_forest_count A (square g) hAnti J hf, hc,hParity,pow_add,pow_mul]
  push_cast
  rw [neg_eq_neg_one_mul,mul_pow]
  norm_num
  field_simp

theorem full_term [LinearOrder Edge] (A : RightAction G Q) (g : G)
    (hAnti : ∀ x y : Q, x≤y → x=y) (z : ℝ) (x : Q) :
    squareTerm A g z x Finset.univ=-(if A.act x g=x then (1:ℝ) else 0) := by
  unfold squareTerm
  dsimp only
  rw [full_components,full_conditional_count A g hAnti,Finset.card_univ,edge_card]
  split <;> norm_num

theorem marked_F_formula [LinearOrder Edge] (A : RightAction G Q) (g : G)
    (hAnti : ∀ x y : Q, x≤y → x=y) (z : ℝ) (x : Q) :
    (∑ J∈dijoinSelections, squareTerm A g z x J)=4-2*z-(if A.act x g=x then 1 else 0) := by
  classical
  have h (J : Finset Edge) (hJ : J≠{a,b,c,d}) :
      squareTerm A g z x J=(-z)^(3-J.card) := proper_term A g hAnti z x J (edge_univ ▸ hJ)
  have hf := full_term A g hAnti z x
  rw [edge_univ] at hf
  simp [dijoinSelections,Finset.sum_insert,h,hf]
  ring

theorem marked_C_formula [LinearOrder Edge] (A : RightAction G Q) (g : G)
    (hAnti : ∀ x y : Q, x≤y → x=y) (z : ℝ) (x : Q) :
    (∑ J∈(Finset.univ : Finset Edge).powerset, squareTerm A g z x J)=
      4-6*z+4*z^2-z^3-(if A.act x g=x then 1 else 0) := by
  classical
  let f := squareTerm A g z x
  have hp (J : Finset Edge) (hJ : J≠{a,b,c,d}) : f J=(-z)^(3-J.card) :=
    proper_term A g hAnti z x J (edge_univ ▸ hJ)
  have hf : f {a,b,c,d}=-(if A.act x g=x then (1:ℝ) else 0) := by
    rw [← edge_univ]
    exact full_term A g hAnti z x
  change (∑ J∈(Finset.univ : Finset Edge).powerset, f J)=_
  rw [edge_univ, DualityTests.sum_powerset_insert _ _ (by simp : a∉({b,c,d}:Finset Edge))]
  simp only [DualityTests.sum_powerset_insert _ _ (by simp : b∉({c,d}:Finset Edge)),
    DualityTests.sum_powerset_insert _ _ (by simp : c∉({d}:Finset Edge))]
  have hd (k : Finset Edge → ℝ) :
      (∑ J∈({d}:Finset Edge).powerset, k J)=k ∅+k {d} := by
    rw [← show insert d (∅ : Finset Edge)={d} by simp,
      DualityTests.sum_powerset_insert _ _ (by simp)]
    simp
  simp only [hd]
  simp [hp,hf,Finset.ext_iff]
  ring

theorem mark_alpha_gt_one {z : ℝ} (hz : 0<z) (hz' : z<1) :
    1<4-6*z+4*z^2-z^3 ∧ 1<4-2*z := by
  have h₁ : 0<1-z := sub_pos.mpr hz'
  have h₂ : 0<(1-z)^2 := sq_pos_of_pos h₁
  have h₃ : 0<(1-z)^3 := pow_pos h₁ _
  constructor <;> linarith

end Saf.MarkedSquare
