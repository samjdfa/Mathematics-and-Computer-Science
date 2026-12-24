import Saf.RootedBlockGraph

open scoped BigOperators Topology
open Filter Polynomial

namespace Saf.Articulation

variable {G Q : Type} [Group G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

def ScalesTo (D : RootedBlockGraph G) (useDijoins : Bool) (A : RightAction G Q) (z : ℝ)
    (f : Q → ℝ) : Prop :=
  ∃ scale : ℝ, 0<scale ∧ ∀ s, D.value useDijoins A z s=scale*f s

theorem ScalesTo.attach {D H : RootedBlockGraph G} {useDijoins : Bool}
    {A : RightAction G Q} {z : ℝ} {f g : Q → ℝ}
    (hD : ScalesTo D useDijoins A z f) (hH : ScalesTo H useDijoins A z g) :
    ScalesTo (D.attach D.root H) useDijoins A z (fun s => f s*g s) := by
  obtain ⟨a,ha,hf⟩ := hD
  obtain ⟨b,hb,hg⟩ := hH
  exact ⟨a*b,mul_pos ha hb,fun s => by rw [attached_root_value,hf,hg]; ring⟩

noncomputable def prependLink (useDijoins : Bool) (D : RootedBlockGraph G) : RootedBlockGraph G :=
  if useDijoins then
    (squareBlock (1:G) MarkedSquare.Vertex.left).attach MarkedSquare.Vertex.right D
  else (edgeBlock G).attach true D

def attenuation (useDijoins : Bool) (z : ℝ) : ℝ :=
  if useDijoins then 1-2*z/3 else 1-z

def linkScale (useDijoins : Bool) : ℝ := if useDijoins then 3 else 1

theorem prependLink_value (useDijoins : Bool) (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (D : RootedBlockGraph G) (z : ℝ) (s : Q) :
    (prependLink useDijoins D).value useDijoins A z s=
      linkScale useDijoins*attenuatedCenter (attenuation useDijoins z) (D.value useDijoins A z) s := by
  cases useDijoins
  · rw [prependLink,if_neg Bool.false_ne_true,attached_value]
    change terminalValue false A (identityEdge G) false true s z (D.value false A z)=_
    rw [identity_edge_operator A hAnti,attenuatedCenter_C]
    simp [linkScale,attenuation]
  · rw [prependLink,if_pos rfl,attached_value]
    letI : LinearOrder MarkedSquare.Edge := coordinateOrder _
    change terminalValue true A (MarkedSquare.square (1:G)) .left .right s z (D.value true A z)=_
    rw [identity_square_operator A hAnti]
    simp only [linkScale,attenuation,if_true]
    rw [← attenuatedCenter_F]
    ring

noncomputable def chain (useDijoins : Bool) (D : RootedBlockGraph G) : ℕ → RootedBlockGraph G
  | 0 => D
  | n+1 => prependLink useDijoins (chain useDijoins D n)

private theorem attenuatedCenter_mul (a c : ℝ) (f : Q → ℝ) (x : Q) :
    attenuatedCenter a (fun t => c*f t) x=c*attenuatedCenter a f x := by
  have h : uniformMean (fun t => c*f t)=c*uniformMean f := by
    simpa using uniformMean_affine c 0 f
  unfold attenuatedCenter centerMean
  rw [h]
  ring

theorem chain_value (useDijoins : Bool) (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (D : RootedBlockGraph G) (z : ℝ) (n : ℕ) (s : Q) :
    (chain useDijoins D n).value useDijoins A z s=
      (linkScale useDijoins)^n*attenuatedCenter ((attenuation useDijoins z)^n)
        (D.value useDijoins A z) s := by
  induction n generalizing s with
  | zero => simp [chain,attenuatedCenter_one]
  | succ n ih =>
    rw [chain,prependLink_value useDijoins A hAnti]
    rw [funext ih,attenuatedCenter_mul,congrFun (attenuatedCenter_comp _ _ _) s,pow_succ',pow_succ']
    ring

theorem ScalesTo.chain {D : RootedBlockGraph G} {useDijoins : Bool} {A : RightAction G Q}
    {z : ℝ} {f : Q → ℝ} (hD : ScalesTo D useDijoins A z f)
    (hAnti : ∀ x y : Q, x≤y → x=y) (n : ℕ) :
    ScalesTo (chain useDijoins D n) useDijoins A z
      (attenuatedCenter ((attenuation useDijoins z)^n) f) := by
  obtain ⟨c,hc,hEq⟩ := hD
  have hL : 0<linkScale useDijoins := by cases useDijoins <;> norm_num [linkScale]
  refine ⟨(linkScale useDijoins)^n*c,by positivity,fun s => ?_⟩
  rw [chain_value useDijoins A hAnti,funext hEq,attenuatedCenter_mul,mul_assoc]

def markAlpha (useDijoins : Bool) (z : ℝ) : ℝ :=
  if useDijoins then 4-2*z else 4-6*z+4*z^2-z^3

noncomputable def oneMark (useDijoins : Bool) (A : RightAction G Q) (g : G) (z : ℝ) (s : Q) : ℝ := by
  classical
  exact 1-(if A.act s g=s then 1 else 0)/markAlpha useDijoins z

theorem oneMark_scales (useDijoins : Bool) (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) (g : G) {z : ℝ} (hz : 0<z) (hz' : z<1) :
    ScalesTo (squareBlock g .source) useDijoins A z (oneMark useDijoins A g z) := by
  let α := markAlpha useDijoins z
  have hα : 1<α := by
    obtain ⟨hC,hF⟩ := MarkedSquare.mark_alpha_gt_one hz hz'
    cases useDijoins
    · exact hC
    · exact hF
  refine ⟨α,by linarith,fun s => ?_⟩
  classical
  have hα₀ : α≠0 := by linarith
  letI : LinearOrder MarkedSquare.Edge := coordinateOrder _
  have hValue : (squareBlock g .source).value useDijoins A z s=
      α-(if A.act s g=s then 1 else 0) := by
    cases useDijoins
    · exact MarkedSquare.conditionalValue_C A g hAnti s z
    · exact MarkedSquare.conditionalValue_F A g hAnti s z
  rw [hValue]
  change α-(if A.act s g=s then 1 else 0)=α*(1-(if A.act s g=s then 1 else 0)/α)
  field_simp
  ring

noncomputable def repeatBlock (D : RootedBlockGraph G) : ℕ → RootedBlockGraph G
  | 0 => pointBlock G
  | n+1 => D.attach D.root (repeatBlock D n)

theorem ScalesTo.repeatBlock {D : RootedBlockGraph G} {useDijoins : Bool} {A : RightAction G Q}
    {z : ℝ} {f : Q → ℝ} (hD : ScalesTo D useDijoins A z f) (n : ℕ) :
    ScalesTo (repeatBlock D n) useDijoins A z (fun s => (f s)^n) := by
  induction n with
  | zero => exact ⟨1,one_pos,fun s => by simp [repeatBlock,pointBlock_value]⟩
  | succ n ih => simpa only [repeatBlock,pow_succ'] using hD.attach ih

noncomputable def attachBlocks : List (RootedBlockGraph G) → RootedBlockGraph G
  | [] => pointBlock G
  | D::Ds => D.attach D.root (attachBlocks Ds)

theorem attachBlocks_scales {I : Type} (D : I → RootedBlockGraph G) (useDijoins : Bool)
    (A : RightAction G Q) (z : ℝ) (f : I → Q → ℝ)
    (hD : ∀ i, ScalesTo (D i) useDijoins A z (f i)) (S : List I) :
    ScalesTo (attachBlocks (S.map D)) useDijoins A z (fun s => (S.map (fun i => f i s)).prod) := by
  induction S with
  | nil => exact ⟨1,one_pos,fun s => by simp [attachBlocks,pointBlock_value]⟩
  | cons i S ih => simpa only [List.map_cons,List.prod_cons,attachBlocks] using (hD i).attach ih

noncomputable def markGraph [DecidableEq G] (S : Finset G) (n : ℕ) : RootedBlockGraph G :=
  attachBlocks (S.toList.map (fun g => repeatBlock (squareBlock g .source) n))

theorem markGraph_scales [DecidableEq G] (useDijoins : Bool) (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) {z : ℝ} (hz : 0<z) (hz' : z<1) (S : Finset G) (n : ℕ) :
    ScalesTo (markGraph S n) useDijoins A z (repeatedSquareMark A S (markAlpha useDijoins z) n) := by
  classical
  have h := attachBlocks_scales (fun g => repeatBlock (squareBlock g .source) n)
    useDijoins A z (fun g s => oneMark useDijoins A g z s ^ n)
    (fun g => (oneMark_scales useDijoins A hAnti g hz hz').repeatBlock n) S.toList
  simpa [markGraph,repeatedSquareMark,oneMark,Finset.prod_toList] using h

noncomputable def markedArm [DecidableEq G] (useDijoins : Bool) (S U : Finset G) (n : ℕ) :
    ℕ → RootedBlockGraph G
  | 0 => chain useDijoins (markGraph U n) n
  | t+1 => chain useDijoins ((markGraph S n).attach (markGraph S n).root
      (markedArm useDijoins S U n t)) n

theorem markedArm_scales [DecidableEq G] (useDijoins : Bool) (A : RightAction G Q)
    (hAnti : ∀ x y : Q, x≤y → x=y) {z : ℝ} (hz : 0<z) (hz' : z<1)
    (S U : Finset G) (n t : ℕ) :
    ScalesTo (markedArm useDijoins S U n t) useDijoins A z
      (finiteArm (attenuation useDijoins z) (repeatedSquareMark A S (markAlpha useDijoins z))
        (repeatedSquareMark A U (markAlpha useDijoins z)) n t) := by
  induction t with
  | zero => exact (markGraph_scales useDijoins A hAnti hz hz' U n).chain hAnti n
  | succ t ih => exact ((markGraph_scales useDijoins A hAnti hz hz' S n).attach ih).chain hAnti n

/-- A negative conditional moment produces a single finite input
to the original polynomial. The assembled graph carries all of
the simple, bipartite, acyclic and reduced-input conditions. -/
theorem finite_mark_test_graph {I : Type} [Fintype I] [DecidableEq G]
    (useDijoins : Bool) (A : RightAction G Q) (hAnti : ∀ x y : Q, x≤y → x=y)
    (z : ℝ) (hz : 0<z) (hz' : z<1) (S : Finset G) (U : I → Finset G)
    (W : Finset Q) (Y : I → Finset Q)
    (hW : W.Nonempty) (hY : ∀ i, Y i⊆W)
    (hS : ∀ x, x∈W ↔ x∈movedFor A (↑S : Set G))
    (hU : ∀ i x, x∈Y i ↔ x∈movedFor A (↑(U i) : Set G))
    (hNeg : uniformMean (restrictSpins W (fun x =>
      ∏ i, (spinIndicator (Y i) x-spinMass (Y i)/spinMass W)))<0) :
    ∃ D : RootedBlockGraph G,
      eval₂ (Rat.castHom ℝ) (-z) (if useDijoins then negativeF A D.digraph else negativeC A D.digraph)<0 := by
  classical
  let α := markAlpha useDijoins z
  let a := attenuation useDijoins z
  have hα : 1<α := by
    obtain ⟨hC,hF⟩ := MarkedSquare.mark_alpha_gt_one hz hz'
    cases useDijoins
    · exact hC
    · exact hF
  have ha : 0≤a := by cases useDijoins <;> simp [a,attenuation] <;> linarith
  have ha' : a<1 := by cases useDijoins <;> simp [a,attenuation] <;> linarith
  let w := repeatedSquareMark A S α
  let m := fun i => repeatedSquareMark A (U i) α
  have hWlim (x) : Tendsto (fun n => w n x) atTop (𝓝 (spinIndicator W x)) := by
    simpa [spinIndicator,hS x] using repeated_mark_limit A S α hα x
  have hYlim (i x) : Tendsto (fun n => m i n x) atTop (𝓝 (spinIndicator (Y i) x)) := by
    simpa [spinIndicator,hU i x] using repeated_mark_limit A (U i) α hα x
  obtain ⟨t,n,hF⟩ := finite_test_negative a ha ha' W Y hW hY w m hWlim hYlim hNeg
  let D₀ := markGraph S n
  let Arms := attachBlocks ((Finset.univ : Finset I).toList.map
    (fun i => markedArm useDijoins S (U i) n t))
  let D := D₀.attach D₀.root Arms
  have hArm : ScalesTo Arms useDijoins A z (fun s => ∏ i, finiteArm a w (m i) n t s) := by
    simpa [Arms,Finset.prod_toList] using attachBlocks_scales (fun i => markedArm useDijoins S (U i) n t)
      useDijoins A z (fun i => finiteArm a w (m i) n t)
      (fun i => markedArm_scales useDijoins A hAnti hz hz' S (U i) n t) (Finset.univ : Finset I).toList
  obtain ⟨c,hc,hValue⟩ := (markGraph_scales useDijoins A hAnti hz hz' S n).attach hArm
  refine ⟨D,?_⟩
  rw [← mean_conditionalValue useDijoins A D.digraph D.root z]
  change uniformMean (D.value useDijoins A z)<0
  rw [funext hValue]
  simpa using (show uniformMean (fun x => c*(w n x*∏ i, finiteArm a w (m i) n t x)+0)<0 by
    rw [uniformMean_affine,add_zero]
    exact mul_neg_of_pos_of_neg hc hF)

end Saf.Articulation
