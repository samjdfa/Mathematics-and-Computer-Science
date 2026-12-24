import P1_PrescribedSubsets.Proofs.MinorTest
/-! Lemma 5.2, including the equality of the two subspaces.
Here the tight cut keeps all original labels of the second basis. -/
namespace BasisExchange.P1.Minors
open Set Matroid Submodule Represented Cut Serial Coordinates Compress Triples
noncomputable section
open scoped Classical
variable {E K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype E]
  [FiniteDimensional K V] {v : E → V} {A B X Y L : Set E} {f g : E → V →ₗ[K] K}
  {x d : E}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def evalAt (w : X → K) : (X → K) →ₗ[K] K :=
  ∑ j : X, w j • LinearMap.proj j

def synth (v : E → V) (w : X → K) : V :=
  ∑ j : X, w j • v j.val

def readX (f : E → V →ₗ[K] K) (X : Set E) : V →ₗ[K] (X → K) :=
  LinearMap.pi fun j => f j.val

theorem read_synth (hf : Coord K v A f) (hx : X ⊆ A \ B) (w : X → K) :
    readX f X (synth v w) = w := by
  funext j
  change f j.val (∑ i : X, w i • v i.val) = w j
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,fun (i : X) => hf j.val (hx j.property).1 i.val (hx i.property).1]
  simp [← Subtype.ext_iff,mul_ite]

theorem synth_out (v : E → V) (f : E → V →ₗ[K] K) (X : Set E) (i : E) :
    synth v (out v f X i) = proj v f X (v i) := by
  rw [proj_apply,sumOn]
  exact (Finset.sum_subtype X.toFinset (fun j => (mem_toFinset : j ∈ X.toFinset ↔ j ∈ X))
    (fun j => f j (v i) • v j)).symm

theorem eval_row (w : X → K) (g : E → V →ₗ[K] K) (i : E) (v : E → V) :
    evalAt w (row v g X i) = g i (synth v w) := by
  simp [evalAt,LinearMap.sum_apply,synth,row,map_sum]

theorem coordinate_identity (hb : (VM K v).IsBase B) (hf : Coord K v A f)
    (hg : Coord K v B g) (hx : X ⊆ A \ B) (w : X → K) :
    ∑ i ∈ B.toFinset, evalAt w (row v g X i) • out v f X i = w := by
  have hh : synth v w ∈ span K (v '' B) := by
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (base_span hb j.val)
  have he := congrArg (readX f X) (expand hg Subset.rfl hh)
  rw [read_synth hf hx,sumOn,map_sum] at he
  simp only [eval_row,map_smul] at *
  exact he

theorem tight_annihilator (hb : (VM K v).IsBase B) (hf : Coord K v A f)
    (hg : Coord K v B g) (hx : X ⊆ A \ B) (hl : L ⊆ B \ {d})
    (hgood : Good (VM K v) A B X Y)
    (hu : insert d L ⊆ (VM K v).closure ((Y ∩ L) ∪ (A \ X)))
    (hw : L ⊆ (VM K v).closure ((L \ Y) ∪ X)) (hd : d ∈ B) :
    (∀ w : X → K, w ∈ span K (out v f X '' L) ↔
      ∀ z ∈ span K (row v g X '' (B \ insert d L)), evalAt w z = 0) ∧
    evalAt (out v f X d) (row v g X d) = 0 := by
  obtain ⟨hp,hs,_⟩ := invariant_span hb hf hx hl hgood hu hw
  have hzero (i j : E) (hi : i ∈ insert d L) (hj : j ∈ B) (hn : j ∉ L) :
      evalAt (out v f X i) (row v g X j) = 0 := by
    rw [eval_row,synth_out]
    apply span_zero _ (hs (hp i hi))
    intro k hk
    exact (hg j hj k (hl hk).1).trans (if_neg (fun (e : j = k) => hn (e.symm ▸ hk)))
  have hu' (i : E) (hi : i ∈ insert d L) : out v f X i ∈ span K (out v f X '' L) := by
    have incl : span K ((proj v f X ∘ v) '' (Y ∩ L)) ≤
        (span K (out v f X '' L)).comap (readX f X) := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change readX f X (proj v f X (v j)) ∈ span K (out v f X '' L)
      rw [← synth_out,read_synth hf hx]
      exact subset_span ⟨j,hj.2,rfl⟩
    have he : readX f X (proj v f X (v i)) ∈ span K (out v f X '' L) := incl (hp i hi)
    rwa [← synth_out,read_synth hf hx] at he
  refine ⟨?_,hzero d d (mem_insert _ _) hd (fun h => (hl h).2 rfl)⟩
  intro w
  constructor
  · intro hm z hz
    apply span_zero _ hz
    intro j hj
    have hs' (a b : X → K) : evalAt a b = evalAt b a := by
      simp only [evalAt,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hs']
    apply span_zero _ hm
    intro i hi
    rw [hs']
    exact hzero i j (Or.inr hi) hj.1 (fun h => hj.2 (Or.inr h))
  · intro h
    rw [← coordinate_identity hb hf hg hx w]
    apply Submodule.sum_mem
    intro i hi
    by_cases hmem : i ∈ insert d L
    · exact Submodule.smul_mem _ _ (hu' i hmem)
    · rw [h _ (subset_span ⟨i,⟨mem_toFinset.mp hi,hmem⟩,rfl⟩),zero_smul]
      exact zero_mem _

theorem annihilator (ha : (VM K v).IsBase A) (hb : (VM K v).IsBase B)
    (hf : Coord K v A f) (hg : Coord K v B g) (hx : X ⊆ A \ B) (hxx : x ∈ X)
    (hdb : d ∈ B \ A) (step : Good (VM K v) A B {x} {d})
    (exclude_d : ∀ Z ⊆ B \ A, Good (VM K v) A B X Z → d ∉ Z) :
    ∃ L ⊆ B \ {d}, (∀ w : X → K, w ∈ span K (out v f X '' L) ↔
      ∀ z ∈ span K (row v g X '' (B \ insert d L)), evalAt w z = 0) ∧
    evalAt (out v f X d) (row v g X d) = 0 := by
  obtain ⟨Y,hy,_,h₁,h₂⟩ := multiple_exchange ha hb (Set.toFinite _) hx
  have hgood : Good (VM K v) A B X Y := ⟨h₁,h₂⟩
  obtain ⟨L,hl,_,_,hu,hw⟩ := invariant_cut_at ha hb (Set.toFinite _) hx hy hgood hxx hdb step exclude_d
  exact ⟨L,hl,tight_annihilator hb hf hg hx hl hgood hu hw hdb.1⟩
end
end BasisExchange.P1.Minors
