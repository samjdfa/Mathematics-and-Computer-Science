import Saf.ForestKernelCancellation

open scoped BigOperators

namespace Saf

variable {G Q : Type*} [Group G] [Fintype G] [Fintype Q] [Nonempty Q] [PartialOrder Q]

theorem conjugate_stabilizer_iff (A : RightAction G Q) (x : Q) (g h : G) :
    h∈pointStabilizer A (A.act x g) ↔ (g*h*g⁻¹)∈pointStabilizer A x := by
  change A.act (A.act x g) h=A.act x g ↔ A.act x (g*h*g⁻¹)=x
  rw [← A.act_mul]
  constructor
  · intro he
    rw [← A.act_mul,he,← A.act_mul,mul_inv_cancel,A.act_one]
  · intro he
    apply (A.translate g⁻¹).injective
    change A.act (A.act x (g*h)) g⁻¹=A.act (A.act x g) g⁻¹
    rw [A.act_mul,he,A.act_mul,mul_inv_cancel,A.act_one]

noncomputable def stabilizerTransportEquiv (A : RightAction G Q) (x : Q) (g : G) :
    pointStabilizer A (A.act x g) ≃ pointStabilizer A x := by
  refine ⟨fun h => ⟨g*h.val*g⁻¹,(conjugate_stabilizer_iff A x g h.val).mp h.property⟩,
    fun h => ⟨g⁻¹*h.val*g,(conjugate_stabilizer_iff A x g _).mpr ?_⟩,?_,?_⟩
  · simpa [mul_assoc] using h.property
  · intro h
    exact Subtype.ext (by simp [mul_assoc])
  · intro h
    exact Subtype.ext (by simp [mul_assoc])

theorem chain_stabilizer_transport (A : RightAction G Q)
    (hChain : ∀ x y, pointStabilizer A x≤pointStabilizer A y ∨ pointStabilizer A y≤pointStabilizer A x)
    (x : Q) (g : G) : pointStabilizer A (A.act x g)=pointStabilizer A x := by
  classical
  let H := pointStabilizer A (A.act x g)
  let K := pointStabilizer A x
  have hCard : Fintype.card H=Fintype.card K := Fintype.card_congr (stabilizerTransportEquiv A x g)
  have hEq (P T : Subgroup G) (h : P≤T) (hC : Fintype.card P=Fintype.card T) : P=T := by
    let f (p : P) : T := ⟨p.val,h p.property⟩
    have hi : Function.Injective f := fun a b he => Subtype.ext (congrArg Subtype.val he)
    have hs : Function.Surjective f :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hC)).mp hi
    exact le_antisymm h (fun y hy => by
      obtain ⟨z,he⟩ := hs ⟨y,hy⟩
      exact congrArg Subtype.val he ▸ z.property)
  rcases hChain (A.act x g) x with h|h
  · exact hEq H K h hCard
  · exact (hEq K H h hCard.symm).symm

structure StabilizerIndex (A : RightAction G Q) (r : ℕ) where
  subgroup : Fin r → Subgroup G
  index : Q → Fin r
  increasing : StrictMono subgroup
  covers : Function.Surjective index
  realizes : ∀ x, pointStabilizer A x=subgroup (index x)

variable {r : ℕ} {A : RightAction G Q} (I : StabilizerIndex A r)

theorem StabilizerIndex.chain : ∀ x y, pointStabilizer A x≤pointStabilizer A y ∨
    pointStabilizer A y≤pointStabilizer A x := by
  intro x y
  rw [I.realizes,I.realizes]
  exact (le_total (I.index x) (I.index y)).imp (I.increasing.monotone) (I.increasing.monotone)

theorem StabilizerIndex.transport (x : Q) (g : G) : I.index (A.act x g)=I.index x := by
  apply I.increasing.injective
  rw [← I.realizes,← I.realizes]
  exact chain_stabilizer_transport A I.chain x g

noncomputable def StabilizerIndex.probability (i : Fin r) : ℝ :=
  spinMass (Finset.univ.filter (fun x => I.index x=i))

theorem StabilizerIndex.probability_pos (i : Fin r) : 0<I.probability i := by
  classical
  obtain ⟨x,hx⟩ := I.covers i
  have hs : (Finset.univ.filter (fun x => I.index x=i)).Nonempty :=
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  unfold StabilizerIndex.probability spinMass
  exact div_pos (by exact_mod_cast Finset.card_pos.mpr hs) (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Q))

theorem StabilizerIndex.probability_total : (∑ i, I.probability i)=1 := by
  classical
  unfold StabilizerIndex.probability spinMass
  rw [← Finset.sum_div,← Nat.cast_sum,sum_level_sizes]
  simp [Fintype.card_ne_zero]

noncomputable def StabilizerIndex.markBound (F : Finset G) : ℕ := by
  classical
  let bad := (Finset.univ : Finset (Fin r)).filter (fun i => ∃ g∈F, g∈I.subgroup i)
  exact if h : bad.Nonempty then (bad.min' h).val else r

theorem StabilizerIndex.markBound_iff (F : Finset G) (i : Fin r) :
    i.val<I.markBound F ↔ ∀ g∈F, g∉I.subgroup i := by
  classical
  let B := (Finset.univ : Finset (Fin r)).filter (fun i => ∃ g∈F, g∈I.subgroup i)
  by_cases h : B.Nonempty
  · let j := B.min' h
    have hj := (Finset.mem_filter.mp (Finset.min'_mem B h)).2
    change i.val<(if h : B.Nonempty then (B.min' h).val else r) ↔ _
    rw [dif_pos h]
    constructor
    · intro hval g hg hs
      exact (not_lt_of_ge (Finset.min'_le B _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg,hs⟩))) hval
    · intro hNo
      by_contra hn
      obtain ⟨g,hg,hj'⟩ := hj
      have hji : j≤i := by exact le_of_not_gt hn
      exact hNo g hg (I.increasing.monotone hji hj')
  · have hNo (g : G) (hg : g∈F) : g∉I.subgroup i :=
      fun he => h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg,he⟩⟩
    change i.val<(if h : B.Nonempty then (B.min' h).val else r) ↔ _
    rw [dif_neg h]
    exact ⟨fun _ => hNo,fun _ => i.isLt⟩

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]

noncomputable def corePotential (D : GainDigraph V E G) (B : Finset E)
    (hB : SpanningForest D B) : V → G :=
  (forest_potential D B hB).choose

noncomputable def activeTestGain (D : GainDigraph V E G) (B : Finset E)
    (hB : SpanningForest D B) (e : E) : G :=
  corePotential D B hB (D.tail e)*D.gain e*(corePotential D B hB (D.head e))⁻¹

noncomputable def componentTestGains (D : GainDigraph V E G) (B : Finset E)
    (hB : SpanningForest D B) (c : Components D (↑B)) : Finset G := by
  classical
  exact ((externalActivity D B).filter (fun e => componentVertex D B (D.tail e)=c)).image
    (activeTestGain D B hB)

/-- For an active edge the two ends share a core root. The
failure test on transported spins is exactly nonmembership
of the cycle gain in that root spin's stabilizer. -/
theorem core_active_test_iff (D : GainDigraph V E G) (B : Finset E) (hB : SpanningForest D B)
    (f : V → Q) (hF : EqualTransport A D B f) (e : E) (he : activeEdge D B e) :
    (A.act (f (D.tail e)) (D.gain e)=f (D.head e)) ↔
      activeTestGain D B hB e∈I.subgroup (I.index (f (D.tail e))) := by
  let p := corePotential D B hB
  have hp : ∀ e∈B, p (D.tail e)*D.gain e=p (D.head e) :=
    (forest_potential D B hB).choose_spec
  have hNorm : Ties D (↑B) (fun v => A.act (f v) (p v)⁻¹) := by
    intro d hd
    rw [← hF d hd,A.act_mul,← hp d hd,mul_inv_rev,mul_inv_cancel_left]
  have hConn : (componentSetoid D (↑B)).r (D.tail e) (D.head e) :=
    component_mono D (fun e he => (Finset.mem_filter.mp he).1) he
  let x := A.act (f (D.tail e)) (p (D.tail e))⁻¹
  have hTail : f (D.tail e)=A.act x (p (D.tail e)) := by
    dsimp [x]
    rw [A.act_mul,inv_mul_cancel,A.act_one]
  have hHead : f (D.head e)=A.act x (p (D.head e)) := by
    rw [show x=A.act (f (D.head e)) (p (D.head e))⁻¹ from hNorm.component_constant hConn,
      A.act_mul,inv_mul_cancel,A.act_one]
  have hIndex : I.index x=I.index (f (D.tail e)) := I.transport _ _
  rw [← hIndex,← I.realizes]
  change _ ↔ A.act x (p (D.tail e)*D.gain e*(p (D.head e))⁻¹)=x
  rw [hTail,hHead,A.act_mul]
  constructor
  · intro h
    rw [← A.act_mul,h,A.act_mul,mul_inv_cancel,A.act_one]
  · intro h
    apply (A.translate ((p (D.head e))⁻¹)).injective
    change A.act (A.act x (p (D.tail e)*D.gain e)) (p (D.head e))⁻¹=
      A.act (A.act x (p (D.head e))) (p (D.head e))⁻¹
    rw [A.act_mul,A.act_mul,mul_inv_cancel,A.act_one,h]

end Saf
