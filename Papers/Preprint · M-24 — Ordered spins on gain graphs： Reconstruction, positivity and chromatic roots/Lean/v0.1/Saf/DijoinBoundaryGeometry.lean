import Saf.LeastComponentJoins

open Module Submodule
open scoped BigOperators

namespace Saf

variable {V E G : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [Fintype E] [LinearOrder E] [Group G]

def cutVector (D : GainDigraph V E G) (e : E) : V → ℝ :=
  Pi.single (D.head e) 1-Pi.single (D.tail e) 1

def vertexFunctional (p : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ v, p v*f v
  map_add' f g := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem vertexFunctional_single (p : V → ℝ) (v : V) :
    vertexFunctional p (Pi.single v 1)=p v := by
  classical
  change (∑ i, p i*Pi.single v (1:ℝ) i)=p v
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [Pi.single_apply,hb,hb.symm]
  · simp

theorem vertexFunctional_cutVector (D : GainDigraph V E G) (p : V → ℝ) (e : E) :
    vertexFunctional p (cutVector D e)=p (D.head e)-p (D.tail e) := by
  rw [cutVector,map_sub,vertexFunctional_single,vertexFunctional_single]

/-- The faces missing a directed cut are precisely those lying
in the zero set of a supporting linear functional on the arc
cone, with a strict inequality on at least one generator. -/
theorem missed_cut_iff_supporting_functional (D : GainDigraph V E G) (J : Finset E) :
    ¬ Dijoin D (↑J) ↔ ∃ φ : (V → ℝ) →ₗ[ℝ] ℝ,
      (∀ e, 0≤φ (cutVector D e)) ∧ (∃ e, 0<φ (cutVector D e)) ∧
      ∀ e∈J, φ (cutVector D e)=0 := by
  classical
  constructor
  · intro h
    unfold Dijoin at h
    push_neg at h
    obtain ⟨U,hU,hm⟩ := h
    let p (v : V) : ℝ := if v∈U then 0 else 1
    refine ⟨vertexFunctional p,fun e => ?_,?_,fun e he => ?_⟩
    · rw [vertexFunctional_cutVector]
      by_cases hh : D.head e∈U
      · simp [p,hh,hU.2 e hh]
      · by_cases ht : D.tail e∈U <;> simp [p,hh,ht]
    · obtain ⟨e,ht,hh⟩ := hU.1
      exact ⟨e,by rw [vertexFunctional_cutVector]; simp [p,ht,hh]⟩
    · rw [vertexFunctional_cutVector]
      by_cases ht : D.tail e∈U
      · have hh : D.head e∈U := by
          by_contra hn
          exact hm e he ht hn
        simp [p,ht,hh]
      · have hh : D.head e∉U := fun h => ht (hU.2 e h)
        simp [p,ht,hh]
  · rintro ⟨φ,hn,⟨e,he⟩,hJ⟩
    let p (v : V) := φ (Pi.single v 1)
    have hP (a : E) : φ (cutVector D a)=p (D.head a)-p (D.tail a) := φ.map_sub _ _
    let U : Set V := {v | p v≤p (D.tail e)}
    have hU : DirectedCut D U := by
      refine ⟨⟨e,le_rfl,?_⟩,?_⟩
      · show ¬ p (D.head e)≤p (D.tail e)
        rw [hP] at he
        linarith
      · intro a ha
        have h := hn a
        rw [hP] at h
        exact (sub_nonneg.mp h).trans ha
    intro hd
    obtain ⟨a,ha,ht,hh⟩ := hd U hU
    have hEq := hJ a ha
    rw [hP,sub_eq_zero] at hEq
    exact hh (by simpa only [Set.mem_setOf_eq,U,hEq] using ht)

noncomputable def functionalFlat (D : GainDigraph V E G) (φ : (V → ℝ) →ₗ[ℝ] ℝ) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => φ (cutVector D e)=0)

theorem functionalFlat_closed (D : GainDigraph V E G) (φ : (V → ℝ) →ₗ[ℝ] ℝ) (e : E)
    (h : (componentSetoid D (↑(functionalFlat D φ))).r (D.tail e) (D.head e)) :
    e∈functionalFlat D φ := by
  classical
  let p (v : V) := φ (Pi.single v 1)
  have hp : Ties D (↑(functionalFlat D φ)) p := by
    intro e he
    have h := (Finset.mem_filter.mp he).2
    rw [cutVector,map_sub,sub_eq_zero] at h
    exact h.symm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [cutVector,map_sub,sub_eq_zero]
    exact (hp.component_constant h).symm⟩

def sumCoordinates : (V → ℝ) →ₗ[ℝ] ℝ :=
  vertexFunctional (fun _ => 1)

theorem connected_cut_vectors_span (D : GainDigraph V E G) (hD : Connected D) :
    span ℝ (Set.range (cutVector D))=LinearMap.ker (sumCoordinates (V := V)) := by
  classical
  let W := span ℝ (Set.range (cutVector D))
  let u (v : V) := Pi.single v (1:ℝ)
  have hW (x y : V) : u y-u x∈W := by
    have h := hD x y
    change Relation.EqvGen (selectedEdge D Set.univ) x y at h
    induction h with
    | rel x y h =>
      obtain ⟨e,_,rfl,rfl⟩ := h
      exact Submodule.subset_span ⟨e,rfl⟩
    | refl x => simpa using W.zero_mem
    | symm x y h ih =>
      rw [← neg_sub]
      exact W.neg_mem ih
    | trans x y z h h' ih ih' =>
      rw [show u z-u x=(u z-u y)+(u y-u x) by abel]
      exact W.add_mem ih' ih
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨e,rfl⟩
    simp [sumCoordinates,vertexFunctional_cutVector]
  · intro f hf
    let x := Classical.choice ‹Nonempty V›
    have hf' : (∑ v, f v)=0 := by
      simpa [sumCoordinates,vertexFunctional] using (show sumCoordinates f=0 from hf)
    have hEq : f=∑ v, f v • (u v-u x) := by
      funext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,u,mul_sub,Finset.sum_sub_distrib]
      rw [← Finset.sum_mul,hf',zero_mul,sub_zero]
      symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Pi.single_apply,hb,hb.symm]
      · simp
    rw [hEq]
    exact W.sum_mem (fun v _ => W.smul_mem _ (hW x v))

theorem connected_cut_vector_dimension (D : GainDigraph V E G) (hD : Connected D) :
    finrank ℝ (span ℝ (Set.range (cutVector D)))=Fintype.card V-1 := by
  let x := Classical.choice ‹Nonempty V›
  have hSur : Function.Surjective (sumCoordinates (V := V)) := by
    intro a
    exact ⟨a • Pi.single x 1,by rw [map_smul,show sumCoordinates (Pi.single x (1:ℝ))=1 from
      vertexFunctional_single (fun _ => 1) x,smul_eq_mul,mul_one]⟩
  have hRank := (sumCoordinates (V := V)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSur,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card] at hRank
  rw [connected_cut_vectors_span D hD]
  omega

end Saf
