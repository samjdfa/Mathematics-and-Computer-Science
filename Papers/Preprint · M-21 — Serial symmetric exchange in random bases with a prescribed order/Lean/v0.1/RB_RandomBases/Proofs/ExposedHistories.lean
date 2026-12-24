import RB_RandomBases.Proofs.BasisMatrices
import RB_RandomBases.Proofs.OrderedMinors

/-! The residual covariance equations on the actual exposed-row fibers. -/
namespace BasisExchange.RB

open scoped BigOperators Classical

noncomputable section

variable {K I J Z : Type} [Field K] [Fintype K]
  [Fintype I] [Fintype J] [Fintype Z]

private def dot {A : Type} [Fintype A] (u v : Rows A K) : K := rowFunctional v u

private theorem dot_symm {A : Type} [Fintype A] (u v : Rows A K) : dot u v = dot v u := by
  simp only [dot,rowFunctional_apply,mul_comm]

private theorem dot_unit {A : Type} [Fintype A] (w : Rows A K) (a : A) :
    dot w (unitRow a) = w a := by
  rw [dot_symm]
  exact rowFunctional_unit w a

abbrev ExposureRows (J I Z K : Type) := Coeff (Rows J K) (Rows I K) (Rows Z K)

private def exposureDot (u v : ExposureRows J I Z K) : K :=
  blockPair dot dot dot u v

abbrev ExposedFrame (J I Z K : Type) [Field K] [Fintype J] [Fintype I] [Fintype Z] :=
  Frames (T := Rows J K) (M := Rows I K) (B := Rows Z K)
    (W := ExposureRows J I Z K) dot dot dot exposureDot

def swapFrame (P : ExposedFrame J I Z K) : ExposedFrame J I Z K where
  left := P.right
  right := P.left
  dual u v := by
    change exposureDot (P.right u) (P.left v) = exposureDot u v
    have h := P.dual v u
    change exposureDot (P.left v) (P.right u) = exposureDot v u at h
    have hs (a b : ExposureRows J I Z K) : exposureDot a b = exposureDot b a := by
      unfold exposureDot blockPair
      rw [dot_symm a.1, dot_symm a.2.1, dot_symm a.2.2]
    rw [hs, h, hs u v]

private def readBottomJ (Q : ExposedFrame J I Z K) : Rows J K →ₗ[K] Rows Z K :=
  LinearMap.pi fun z => rowFunctional (Q.right (0,0,unitRow z)).1

private def readBottomI (Q : ExposedFrame J I Z K) : Rows I K →ₗ[K] Rows Z K :=
  LinearMap.pi fun z => rowFunctional (Q.right (0,0,unitRow z)).2.1

private def readBottomZ (Q : ExposedFrame J I Z K) : Rows Z K →ₗ[K] Rows Z K :=
  LinearMap.pi fun z => rowFunctional (Q.right (0,0,unitRow z)).2.2

private theorem readBottom_eq (Q : ExposedFrame J I Z K)
    (B : Rows Z K ≃ₗ[K] Rows Z K) (hB : B.toLinearMap = readBottomZ Q)
    (v : ExposureRows J I Z K) (j : Z) :
    bottomEquation (readBottomJ Q) (readBottomI Q) B v j =
      exposureDot v (Q.right (0,0,unitRow j)) := by
  unfold bottomEquation
  change (readBottomJ Q v.1) j + (readBottomI Q v.2.1) j + B v.2.2 j = _
  have h := congrFun (congrArg (fun L : Rows Z K →ₗ[K] Rows Z K => L v.2.2) hB) j
  rw [h]
  rfl

private theorem bottom_annihilates (Q : ExposedFrame J I Z K)
    (B : Rows Z K ≃ₗ[K] Rows Z K) (hB : B.toLinearMap = readBottomZ Q)
    (u : Rows J K) (w : Rows I K) :
    bottomEquation (readBottomJ Q) (readBottomI Q) B (Q.left (u,w,0)) = 0 := by
  funext j
  rw [readBottom_eq Q B hB]
  have h := Q.dual (u,w,0) (0,0,unitRow j)
  change exposureDot (Q.left (u,w,0)) (Q.right (0,0,unitRow j)) = exposureDot (u,w,0) (0,0,unitRow j) at h
  rw [h]
  simp [exposureDot,blockPair,dot,rowFunctional]

private def freeResidual (P : ExposedFrame J I Z K) (A : Rows J K ≃ₗ[K] Rows J K)
    (w : Rows I K) : Rows I K :=
  (residual (topSynthesis P.left A) (middleSynthesis P.left) w).1

private def freeResidualEquiv (P : ExposedFrame J I Z K)
    (A : Rows J K ≃ₗ[K] Rows J K) (B : Rows Z K ≃ₗ[K] Rows Z K)
    (hA : ∀ u, (P.left (u,0,0)).1 = A u) (hB : B.toLinearMap = readBottomZ P) :
    Rows I K ≃ₗ[K] Rows I K :=
  partitionedFreeRows P.left A (readBottomJ P) (readBottomI P) B hA
    (fun u => bottom_annihilates P B hB u 0) (fun w => bottom_annihilates P B hB 0 w)

private theorem freeResidualEquiv_apply (P : ExposedFrame J I Z K)
    (A : Rows J K ≃ₗ[K] Rows J K) (B : Rows Z K ≃ₗ[K] Rows Z K)
    (hA : ∀ u, (P.left (u,0,0)).1 = A u) (hB : B.toLinearMap = readBottomZ P)
    (w : Rows I K) :
    freeResidualEquiv P A B hA hB w = freeResidual P A w := rfl

private def middleOperation (L : Rows I K ≃ₗ[K] Rows I K) :
    MiddleChange (dot (A := I) (K := K)) where
  left := L
  right := dualRowChange L
  dual := dualRowChange_eval L

private theorem freeResidual_covariant (P : ExposedFrame J I Z K)
    (A : Rows J K ≃ₗ[K] Rows J K) (L : MiddleChange (dot (A := I) (K := K)))
    (w : Rows I K) :
    freeResidual (P.changeMiddle L) A w = freeResidual P A (L.left w) := by
  have ht : topSynthesis (P.changeMiddle L).left A = topSynthesis P.left A := by
    ext u
    change P.left (A.symm u,L.left 0,0) = P.left (A.symm u,0,0)
    rw [map_zero]
  have hm : middleSynthesis (P.changeMiddle L).left =
      (middleSynthesis P.left).comp L.left.toLinearMap := by
    ext u
    rfl
  simp only [freeResidual,ht,hm,residual_comp,LinearMap.comp_apply]

private theorem swap_change (P : ExposedFrame J I Z K)
    (L : MiddleChange (dot (A := I) (K := K))) :
    swapFrame (P.changeMiddle L) =
      (swapFrame P).changeMiddle ⟨L.right,L.left,by
        intro u v
        rw [dot_symm,L.dual,dot_symm u v]⟩ := rfl

/-- Conditional miss estimate in the actual fiber of the two revealed
top and bottom row blocks. The leading blocks and protected-column
readers are fixed once for the whole fiber. -/
theorem ceiling_at_exposed_history [Nonempty I]
    (P₀ : ExposedFrame J I Z K)
    (A₁ A₂ : Rows J K ≃ₗ[K] Rows J K) (B₁ B₂ : Rows Z K ≃ₗ[K] Rows Z K)
    (hA₁ : ∀ u, (P₀.left (u,0,0)).1 = A₁ u)
    (hA₂ : ∀ u, (P₀.right (u,0,0)).1 = A₂ u)
    (hB₁ : B₁.toLinearMap = readBottomZ P₀)
    (hB₂ : B₂.toLinearMap = readBottomZ (swapFrame P₀))
    (i : I) (S : Finset I) :
    let H := {P : ExposedFrame J I Z K // SameHistory P₀ P}
    let miss (P : H) := ∀ j ∈ S,
      freeResidual P.val A₁ (unitRow i) j = 0 ∨ freeResidual (swapFrame P.val) A₂ (unitRow i) j = 0
    (Nat.card {P : H // miss P} : ℝ) / Nat.card H ≤ missCeiling (Fintype.card K) (Fintype.card I) S.card := by
  let H := {P : ExposedFrame J I Z K // SameHistory P₀ P}
  letI : Nonempty H := ⟨⟨P₀,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩
  letI : Finite (ExposedFrame J I Z K) := Finite.of_injective
    (fun P : ExposedFrame J I Z K => ((P.left : ExposureRows J I Z K → ExposureRows J I Z K),
      (P.right : ExposureRows J I Z K → ExposureRows J I Z K))) (by
        intro P Q he
        have h₁ := LinearEquiv.ext (congrFun (congrArg Prod.fst he))
        have h₂ := LinearEquiv.ext (congrFun (congrArg Prod.snd he))
        cases P
        cases Q
        cases h₁
        cases h₂
        rfl)
  letI : Fintype H := Fintype.ofFinite _
  let C (P : H) := freeResidualEquiv P.val A₁ B₁
    (fun u => (congrArg Prod.fst (P.property.1 u)).trans (hA₁ u))
    (by rw [hB₁]; ext u j; change rowFunctional (P₀.right (0,0,unitRow j)).2.2 u =
      rowFunctional (P.val.right (0,0,unitRow j)).2.2 u; rw [P.property.2.2.2])
  let D (P : H) := freeResidualEquiv (swapFrame P.val) A₂ B₂
    (fun u => (congrArg Prod.fst (P.property.2.2.1 u)).trans (hA₂ u))
    (by rw [hB₂]; ext u j; change rowFunctional (P₀.left (0,0,unitRow j)).2.2 u =
      rowFunctional (P.val.left (0,0,unitRow j)).2.2 u; rw [P.property.2.1])
  let perm (L : Rows I K ≃ₗ[K] Rows I K) := historyPermutation P₀ (middleOperation L)
  dsimp only
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply history_conditional_ceiling i S perm C D
  · intro L P
    rw [freeResidualEquiv_apply]
    exact freeResidual_covariant P.val A₁ (middleOperation L) _
  · intro L P
    rw [freeResidualEquiv_apply]
    change freeResidual (swapFrame (P.val.changeMiddle (middleOperation L))) A₂ (unitRow i) = _
    rw [swap_change,freeResidual_covariant]
    rfl

theorem miss_at_exposed_history [Nonempty I]
    (P₀ : ExposedFrame J I Z K)
    (A₁ A₂ : Rows J K ≃ₗ[K] Rows J K) (B₁ B₂ : Rows Z K ≃ₗ[K] Rows Z K)
    (hA₁ : ∀ u, (P₀.left (u,0,0)).1 = A₁ u)
    (hA₂ : ∀ u, (P₀.right (u,0,0)).1 = A₂ u)
    (hB₁ : B₁.toLinearMap = readBottomZ P₀)
    (hB₂ : B₂.toLinearMap = readBottomZ (swapFrame P₀))
    (i : I) (S : Finset I) :
    let H := {P : ExposedFrame J I Z K // SameHistory P₀ P}
    let miss (P : H) := ∀ j ∈ S,
      freeResidual P.val A₁ (unitRow i) j = 0 ∨ freeResidual (swapFrame P.val) A₂ (unitRow i) j = 0
    (Nat.card {P : H // miss P} : ℝ) / Nat.card H ≤ rho (Fintype.card K)^S.card := by
  exact (ceiling_at_exposed_history P₀ A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ i S).trans
    (missCeiling_le_power _ _ _)

section OriginalMatrices

variable {N : Type} [Fintype N] [DecidableEq N]

/-- Independently ordered row and column partitions of the one original
label set, into the revealed prefix, unrevealed middle and bottom. -/
def splitRows (e : J ⊕ (I ⊕ Z) ≃ N) : Rows N K ≃ₗ[K] ExposureRows J I Z K where
  toFun u := (fun j => u (e (.inl j)), fun i => u (e (.inr (.inl i))),
    fun z => u (e (.inr (.inr z))))
  invFun v n := match e.symm n with
    | .inl j => v.1 j
    | .inr (.inl i) => v.2.1 i
    | .inr (.inr z) => v.2.2 z
  left_inv u := by
    funext n
    have he := e.apply_symm_apply n
    rcases hh : e.symm n with j | (i | z) <;> simpa [hh] using congrArg u he
  right_inv := by
    rintro ⟨u,v,w⟩
    ext j <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem splitRows_dot (e : J ⊕ (I ⊕ Z) ≃ N) (u v : Rows N K) :
    exposureDot (splitRows e u) (splitRows e v) = dot u v := by
  simp only [exposureDot,blockPair,dot,rowFunctional_apply,splitRows,LinearEquiv.coe_mk]
  rw [← Fintype.sum_sum_type, ← Fintype.sum_sum_type]
  exact Fintype.sum_equiv e _ _ (by rintro (j | (i | z)) <;> rfl)

private def leftMatrixEquiv (P : PairedMatrices N K) : Rows N K ≃ₗ[K] Rows N K :=
  LinearEquiv.ofBijective (rowSynthesis P.val.1)
    ⟨(rowSynthesis_pair_injective _ _ P.property).1,
      Finite.injective_iff_surjective.mp (rowSynthesis_pair_injective _ _ P.property).1⟩

private def rightMatrixEquiv (P : PairedMatrices N K) : Rows N K ≃ₗ[K] Rows N K :=
  LinearEquiv.ofBijective (rowSynthesis P.val.2)
    ⟨(rowSynthesis_pair_injective _ _ P.property).2,
      Finite.injective_iff_surjective.mp (rowSynthesis_pair_injective _ _ P.property).2⟩

def exposeMatrix (rows columns : J ⊕ (I ⊕ Z) ≃ N) (P : PairedMatrices N K) :
    ExposedFrame J I Z K where
  left := ((splitRows rows).symm.trans (leftMatrixEquiv P)).trans (splitRows columns)
  right := ((splitRows rows).symm.trans (rightMatrixEquiv P)).trans (splitRows columns)
  dual u v := by
    change exposureDot
      (splitRows columns (rowSynthesis P.val.1 ((splitRows rows).symm u)))
      (splitRows columns (rowSynthesis P.val.2 ((splitRows rows).symm v))) = _
    rw [splitRows_dot, ← (splitRows rows).apply_symm_apply u,
      ← (splitRows rows).apply_symm_apply v, splitRows_dot]
    have h := rowSynthesis_pairing P.val.1 P.val.2 P.property
      ((splitRows rows).symm u) ((splitRows rows).symm v)
    simpa only [dot,rowEval_apply,rowFunctional_apply,mul_comm] using h

private theorem exposureDot_nondegenerate (u v : ExposureRows J I Z K)
    (h : ∀ w, exposureDot w u = exposureDot w v) : u = v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j
    simpa [exposureDot,blockPair,dot_symm (unitRow j),dot_unit,dot,rowFunctional] using
      h (unitRow j,0,0)
  · funext i
    simpa [exposureDot,blockPair,dot_symm (unitRow i),dot_unit,dot,rowFunctional] using
      h (0,unitRow i,0)
  · funext z
    simpa [exposureDot,blockPair,dot_symm (unitRow z),dot_unit,dot,rowFunctional] using
      h (0,0,unitRow z)

private def unexposeLeft (rows columns : J ⊕ (I ⊕ Z) ≃ N) (F : ExposedFrame J I Z K) :
    Rows N K ≃ₗ[K] Rows N K :=
  ((splitRows rows).trans F.left).trans (splitRows columns).symm

/-- Reindexing both matrices preserves the uniform counting law. -/
def exposeMatrixEquiv (rows columns : J ⊕ (I ⊕ Z) ≃ N) :
    PairedMatrices N K ≃ ExposedFrame J I Z K where
  toFun := exposeMatrix rows columns
  invFun := fun F => pairedMatricesEquiv.symm (unexposeLeft rows columns F)
  left_inv P := by
    apply pairedMatricesEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext u j
    simp [unexposeLeft,exposeMatrix,leftMatrixEquiv,pairedMatricesEquiv]
  right_inv F := by
    let P := pairedMatricesEquiv.symm (unexposeLeft rows columns F)
    have hL : (exposeMatrix rows columns P).left = F.left := by
      have hP : pairedMatricesEquiv (I := N) (K := K) P =
          unexposeLeft rows columns F := Equiv.apply_symm_apply _ _
      have hP' : leftMatrixEquiv P = unexposeLeft rows columns F := hP
      ext u j
      simp [exposeMatrix,hP',unexposeLeft]
    have hR : (exposeMatrix rows columns P).right = F.right := by
      apply LinearEquiv.ext
      intro v
      apply exposureDot_nondegenerate
      intro w
      obtain ⟨u,rfl⟩ := F.left.surjective w
      rw [← hL]
      exact ((exposeMatrix rows columns P).dual u v).trans (F.dual u v).symm
    have h (U V : ExposedFrame J I Z K)
        (hu : U.left = V.left) (hv : U.right = V.right) : U = V := by
      cases U
      cases V
      cases hu
      cases hv
      rfl
    exact h _ _ hL hR

/-- A protected bottom minor with invertible row-synthesis has an
invertible column reader as well. The reader is its transpose. -/
def protectedReader (F : ExposedFrame J I Z K)
    (B : Rows Z K ≃ₗ[K] Rows Z K)
    (hB : ∀ u, (F.right (0,0,u)).2.2 = B u) : Rows Z K ≃ₗ[K] Rows Z K := by
  have hBT : readBottomZ F = (dualRowChange B.symm).toLinearMap := by
    ext u j
    change rowFunctional (F.right (0,0,unitRow j)).2.2 u =
      dualRowChange B.symm u j
    rw [hB]
    have h := dualRowChange_eval B.symm (B (unitRow j)) u
    rw [B.symm_apply_apply, rowFunctional_unit] at h
    simpa only [rowFunctional_apply,mul_comm] using h
  exact LinearEquiv.ofBijective (readBottomZ F)
    (by rw [hBT]; exact (dualRowChange B.symm).bijective)

theorem protectedReader_toLinearMap (F : ExposedFrame J I Z K)
    (B : Rows Z K ≃ₗ[K] Rows Z K) (hB : ∀ u, (F.right (0,0,u)).2.2 = B u) :
    (protectedReader F B hB).toLinearMap = readBottomZ F := rfl

/-- Pull the fiber of the revealed blocks back to the original pair
(P,Q). This is a bijection of all completions and of all misses in
any set of middle column labels determined by that history. -/
theorem ceiling_at_matrix_history [Nonempty I]
    (rows columns : J ⊕ (I ⊕ Z) ≃ N) (P₀ : PairedMatrices N K)
    (A₁ A₂ : Rows J K ≃ₗ[K] Rows J K) (B₁ B₂ : Rows Z K ≃ₗ[K] Rows Z K)
    (hA₁ : ∀ u, ((exposeMatrix rows columns P₀).left (u,0,0)).1 = A₁ u)
    (hA₂ : ∀ u, ((exposeMatrix rows columns P₀).right (u,0,0)).1 = A₂ u)
    (hB₁ : ∀ u, ((exposeMatrix rows columns P₀).left (0,0,u)).2.2 = B₁ u)
    (hB₂ : ∀ u, ((exposeMatrix rows columns P₀).right (0,0,u)).2.2 = B₂ u)
    (i : I) (S : Finset I) :
    let E := exposeMatrixEquiv (K := K) rows columns
    let H := {P : PairedMatrices N K // SameHistory (E P₀) (E P)}
    let miss (P : H) := ∀ j ∈ S,
      freeResidual (E P.val) A₁ (unitRow i) j = 0 ∨
      freeResidual (swapFrame (E P.val)) A₂ (unitRow i) j = 0
    (Nat.card {P : H // miss P} : ℝ) / Nat.card H ≤ missCeiling (Fintype.card K) (Fintype.card I) S.card := by
  dsimp only
  let E := exposeMatrixEquiv (K := K) rows columns
  let E' : {P : PairedMatrices N K // SameHistory (E P₀) (E P)} ≃
      {P : ExposedFrame J I Z K // SameHistory (E P₀) P} :=
    { toFun := fun P => ⟨E P.val,P.property⟩
      invFun := fun P => ⟨E.symm P.val, by simpa only [E.apply_symm_apply] using P.property⟩
      left_inv := fun P => Subtype.ext (E.symm_apply_apply P.val)
      right_inv := fun P => Subtype.ext (E.apply_symm_apply P.val) }
  let miss (P : {P : ExposedFrame J I Z K // SameHistory (E P₀) P}) :=
    ∀ j ∈ S, freeResidual P.val A₁ (unitRow i) j = 0 ∨
      freeResidual (swapFrame P.val) A₂ (unitRow i) j = 0
  have hnum : Nat.card {P // miss (E' P)} = Nat.card {P // miss P} := by
    apply Nat.card_congr
    exact ⟨fun x => ⟨E' x.val,x.property⟩,
      fun y => ⟨E'.symm y.val,by simpa only [E'.apply_symm_apply] using y.property⟩,
      fun x => Subtype.ext (E'.symm_apply_apply x.val),
      fun y => Subtype.ext (E'.apply_symm_apply y.val)⟩
  change (Nat.card {P // miss (E' P)} : ℝ) / Nat.card _ ≤ _
  rw [hnum,Nat.card_congr E']
  exact ceiling_at_exposed_history (E P₀) A₁ A₂
    (protectedReader (E P₀) B₂ hB₂) (protectedReader (swapFrame (E P₀)) B₁ hB₁)
    hA₁ hA₂ (protectedReader_toLinearMap _ _ _) (protectedReader_toLinearMap _ _ _) i S

theorem miss_at_matrix_history [Nonempty I]
    (rows columns : J ⊕ (I ⊕ Z) ≃ N) (P₀ : PairedMatrices N K)
    (A₁ A₂ : Rows J K ≃ₗ[K] Rows J K) (B₁ B₂ : Rows Z K ≃ₗ[K] Rows Z K)
    (hA₁ : ∀ u, ((exposeMatrix rows columns P₀).left (u,0,0)).1 = A₁ u)
    (hA₂ : ∀ u, ((exposeMatrix rows columns P₀).right (u,0,0)).1 = A₂ u)
    (hB₁ : ∀ u, ((exposeMatrix rows columns P₀).left (0,0,u)).2.2 = B₁ u)
    (hB₂ : ∀ u, ((exposeMatrix rows columns P₀).right (0,0,u)).2.2 = B₂ u)
    (i : I) (S : Finset I) :
    let E := exposeMatrixEquiv (K := K) rows columns
    let H := {P : PairedMatrices N K // SameHistory (E P₀) (E P)}
    let miss (P : H) := ∀ j ∈ S,
      freeResidual (E P.val) A₁ (unitRow i) j = 0 ∨
      freeResidual (swapFrame (E P.val)) A₂ (unitRow i) j = 0
    (Nat.card {P : H // miss P} : ℝ) / Nat.card H ≤ rho (Fintype.card K)^S.card := by
  exact (ceiling_at_matrix_history rows columns P₀ A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ i S).trans
    (missCeiling_le_power _ _ _)

end OriginalMatrices

/-- The next cut is made by adjoining row i and column j to the prefix. -/
def borderedExposure (P : ExposedFrame J I Z K) (A : Rows J K ≃ₗ[K] Rows J K)
    (i j : I) : Rows J K × K →ₗ[K] Rows J K × K :=
  enlarge A (P.left (0, unitRow i, 0)).1
    ((LinearMap.proj j).comp
      ((LinearMap.fst K (Rows I K) (Rows Z K)).comp
        ((LinearMap.snd K (Rows J K) (Rows I K × Rows Z K)).comp
          (P.left.toLinearMap.comp (LinearMap.inl K (Rows J K) (Rows I K × Rows Z K))))))
    (P.left (0, unitRow i, 0)).2.1 j

theorem freeResidual_iff_cut (P : ExposedFrame J I Z K)
    (A : Rows J K ≃ₗ[K] Rows J K) (i j : I) :
    Function.Bijective (borderedExposure P A i j) ↔ freeResidual P A (unitRow i) j ≠ 0 :=
  enlarge_bijective_iff _ _ _ _

/-- In the unrevealed middle, both enlarged cuts fail to give a choice
in S exactly when the two residual rows miss on S. -/
theorem no_eligible_bordered_iff (P : ExposedFrame J I Z K)
    (A₁ A₂ : Rows J K ≃ₗ[K] Rows J K) (i : I) (S : Finset I) :
    (∀ j ∈ S, ¬ (Function.Bijective (borderedExposure P A₁ i j) ∧
      Function.Bijective (borderedExposure (swapFrame P) A₂ i j))) ↔
    ∀ j ∈ S, freeResidual P A₁ (unitRow i) j = 0 ∨
      freeResidual (swapFrame P) A₂ (unitRow i) j = 0 := by
  simp only [freeResidual_iff_cut, not_and_or, not_ne_iff]

/-- The middle conditional bound can be stated entirely as a failure of
invertibility of the candidate bordered minors. -/
theorem ceiling_bordered_at_matrix_history {N : Type} [Fintype N] [DecidableEq N] [Nonempty I]
    (rows columns : J ⊕ (I ⊕ Z) ≃ N) (P₀ : PairedMatrices N K)
    (A₁ A₂ : Rows J K ≃ₗ[K] Rows J K) (B₁ B₂ : Rows Z K ≃ₗ[K] Rows Z K)
    (hA₁ : ∀ u, ((exposeMatrix rows columns P₀).left (u,0,0)).1 = A₁ u)
    (hA₂ : ∀ u, ((exposeMatrix rows columns P₀).right (u,0,0)).1 = A₂ u)
    (hB₁ : ∀ u, ((exposeMatrix rows columns P₀).left (0,0,u)).2.2 = B₁ u)
    (hB₂ : ∀ u, ((exposeMatrix rows columns P₀).right (0,0,u)).2.2 = B₂ u)
    (i : I) (S : Finset I) :
    let E := exposeMatrixEquiv (K := K) rows columns
    let H := {P : PairedMatrices N K // SameHistory (E P₀) (E P)}
    (Nat.card {P : H // ∀ j ∈ S, ¬
      (Function.Bijective (borderedExposure (E P.val) A₁ i j) ∧
        Function.Bijective (borderedExposure (swapFrame (E P.val)) A₂ i j))} : ℝ) /
      Nat.card H ≤ missCeiling (Fintype.card K) (Fintype.card I) S.card := by
  simpa only [no_eligible_bordered_iff] using
    ceiling_at_matrix_history rows columns P₀ A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ i S

theorem miss_bordered_at_matrix_history {N : Type} [Fintype N] [DecidableEq N] [Nonempty I]
    (rows columns : J ⊕ (I ⊕ Z) ≃ N) (P₀ : PairedMatrices N K)
    (A₁ A₂ : Rows J K ≃ₗ[K] Rows J K) (B₁ B₂ : Rows Z K ≃ₗ[K] Rows Z K)
    (hA₁ : ∀ u, ((exposeMatrix rows columns P₀).left (u,0,0)).1 = A₁ u)
    (hA₂ : ∀ u, ((exposeMatrix rows columns P₀).right (u,0,0)).1 = A₂ u)
    (hB₁ : ∀ u, ((exposeMatrix rows columns P₀).left (0,0,u)).2.2 = B₁ u)
    (hB₂ : ∀ u, ((exposeMatrix rows columns P₀).right (0,0,u)).2.2 = B₂ u)
    (i : I) (S : Finset I) :
    let E := exposeMatrixEquiv (K := K) rows columns
    let H := {P : PairedMatrices N K // SameHistory (E P₀) (E P)}
    (Nat.card {P : H // ∀ j ∈ S, ¬
      (Function.Bijective (borderedExposure (E P.val) A₁ i j) ∧
        Function.Bijective (borderedExposure (swapFrame (E P.val)) A₂ i j))} : ℝ) /
      Nat.card H ≤ rho (Fintype.card K)^S.card := by
  exact (ceiling_bordered_at_matrix_history rows columns P₀ A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ i S).trans
    (missCeiling_le_power _ _ _)

section Release

def joinRemaining (v : Rows I K × Rows Z K) : Rows (I ⊕ Z) K := Sum.elim v.1 v.2

private theorem joinRemaining_injective : Function.Injective (joinRemaining (I := I) (Z := Z) (K := K)) := by
  intro v w h
  exact Prod.ext (funext fun i => congrFun h (.inl i)) (funext fun z => congrFun h (.inr z))

def fullResidual (P : ExposedFrame J I Z K) (A : Rows J K ≃ₗ[K] Rows J K)
    (u : Rows I K) : Rows (I ⊕ Z) K :=
  joinRemaining ((P.left (0,u,0) - topSynthesis P.left A (P.left (0,u,0)).1).2)

private theorem fullResidual_nonzero (P : ExposedFrame J I Z K) (A : Rows J K ≃ₗ[K] Rows J K)
    (hA : ∀ u, (P.left (u,0,0)).1 = A u) {u : Rows I K} (hu : u ≠ 0) :
    fullResidual P A u ≠ 0 := by
  intro h
  have h₂ := joinRemaining_injective (show joinRemaining
    ((P.left (0,u,0) - topSynthesis P.left A (P.left (0,u,0)).1).2) = joinRemaining 0 from h)
  have hp : P.left (0,u,0) - topSynthesis P.left A (P.left (0,u,0)).1 = 0 := by
    refine Prod.ext ?_ h₂
    change (P.left (0,u,0)).1 - (topSynthesis P.left A (P.left (0,u,0)).1).1 = 0
    rw [topSynthesis_pivot P.left A hA,sub_self]
  exact hu (synthesis_disjoint P.left A u _ (sub_eq_zero.mp hp))

def remainingBottom (F : ExposedFrame J I Z K) : Rows (I ⊕ Z) K →ₗ[K] Rows Z K :=
  LinearMap.pi fun z => rowFunctional
    (joinRemaining (F.right (0,0,unitRow z)).2)

private theorem remainingBottom_fullResidual (F : ExposedFrame J I Z K)
    (A : Rows J K ≃ₗ[K] Rows J K) (hA : ∀ a, (F.left (a,0,0)).1 = A a) (u : Rows I K) :
    remainingBottom F (fullResidual F A u) = 0 := by
  let w := F.left (0,u,0) - topSynthesis F.left A (F.left (0,u,0)).1
  have hw₁ : w.1 = 0 := by
    change (F.left (0,u,0)).1 - (topSynthesis F.left A (F.left (0,u,0)).1).1 = 0
    rw [topSynthesis_pivot F.left A hA,sub_self]
  funext z
  have hpair :
      exposureDot w (F.right (0,0,unitRow z)) = 0 := by
    let a := A.symm (F.left (0,u,0)).1
    have hw : w = F.left (-a,u,0) := by
      change F.left (0,u,0) - F.left (a,0,0) = _
      rw [← map_sub]
      congr 1
      exact Prod.ext (zero_sub _) (Prod.ext (sub_zero _) (sub_zero _))
    rw [hw,F.dual]
    simp [exposureDot,blockPair,dot,rowFunctional_apply]
  change rowFunctional (joinRemaining (F.right (0,0,unitRow z)).2) (joinRemaining w.2) = 0
  simp only [rowFunctional_apply,Fintype.sum_sum_type,joinRemaining,Sum.elim_inl,Sum.elim_inr]
  simpa [exposureDot,blockPair,dot,rowFunctional_apply,hw₁] using hpair

def releaseBorder (P : ExposedFrame J I Z K) (A : Rows J K ≃ₗ[K] Rows J K)
    (i : I) (j : I ⊕ Z) : Rows J K × K →ₗ[K] Rows J K × K :=
  enlarge A (P.left (0,unitRow i,0)).1
    (((match j with
      | .inl j => (LinearMap.proj j).comp (LinearMap.fst K (Rows I K) (Rows Z K))
      | .inr j => (LinearMap.proj j).comp (LinearMap.snd K (Rows I K) (Rows Z K))).comp
        ((LinearMap.snd K (Rows J K) (Rows I K × Rows Z K)).comp
          (P.left.toLinearMap.comp (LinearMap.inl K (Rows J K) (Rows I K × Rows Z K))))))
    (joinRemaining (P.left (0,unitRow i,0)).2 j)

theorem releaseBorder_iff (P : ExposedFrame J I Z K) (A : Rows J K ≃ₗ[K] Rows J K)
    (i : I) (j : I ⊕ Z) :
    Function.Bijective (releaseBorder P A i j) ↔ fullResidual P A (unitRow i) j ≠ 0 := by
  cases j <;> exact enlarge_bijective_iff _ _ _ _

/-- Release has a legal next cut even if previously protected
columns have already been used. Only equality of the two bottom
blocks on the remaining labels and the intersecting property matter. -/
theorem release_eligible_minor (F : ExposedFrame J I Z K)
    (A₁ A₂ : Rows J K ≃ₗ[K] Rows J K)
    (hA₁ : ∀ u, (F.left (u,0,0)).1 = A₁ u)
    (hA₂ : ∀ u, (F.right (u,0,0)).1 = A₂ u)
    (hBot : ∀ z : Z, (F.left (0,0,unitRow z)).2 = (F.right (0,0,unitRow z)).2)
    (hCode : Intersecting (remainingBottom F)) (i : I) :
    ∃ j : I ⊕ Z, Function.Bijective (releaseBorder F A₁ i j) ∧
      Function.Bijective (releaseBorder (swapFrame F) A₂ i j) := by
  have hRead : remainingBottom (swapFrame F) = remainingBottom F := by
    ext v z
    change rowFunctional (joinRemaining (F.left (0,0,unitRow z)).2) v =
      rowFunctional (joinRemaining (F.right (0,0,unitRow z)).2) v
    rw [hBot]
  have hi : (unitRow i : Rows I K) ≠ 0 := by
    intro h
    simpa [unitRow] using congrFun h i
  obtain ⟨j,hP,hQ⟩ := hCode (fullResidual F A₁ (unitRow i))
    (fullResidual (swapFrame F) A₂ (unitRow i))
    (remainingBottom_fullResidual F A₁ hA₁ (unitRow i))
    (by rw [← hRead]; exact remainingBottom_fullResidual (swapFrame F) A₂ hA₂ (unitRow i))
    (fullResidual_nonzero F A₁ hA₁ hi) (fullResidual_nonzero (swapFrame F) A₂ hA₂ hi)
  exact ⟨j,(releaseBorder_iff F A₁ i j).mpr hP,(releaseBorder_iff _ A₂ i j).mpr hQ⟩

end Release

section BottomCompletion

def leadingMinor (F : ExposedFrame J (Fin 0) Z K) : Rows J K →ₗ[K] Rows J K :=
  (LinearMap.fst K _ _).comp (F.left.toLinearMap.comp (LinearMap.inl K _ _))

def trailingMinor (F : ExposedFrame J (Fin 0) Z K) : Rows Z K →ₗ[K] Rows Z K :=
  (LinearMap.snd K _ _).comp
    ((LinearMap.snd K _ _).comp (F.left.toLinearMap.comp
      ((LinearMap.inr K _ _).comp (LinearMap.inr K _ _))))

private theorem empty_middle (u : Rows (Fin 0) K) : u = 0 := by
  funext i; exact Fin.elim0 i

/-- The complementary leading/trailing test on the biorthogonal
original pair. When the top of one matrix is invertible, the bottom
of its inverse transpose is invertible, and conversely. -/
theorem paired_complementary_minor (F : ExposedFrame J (Fin 0) Z K) :
    Function.Bijective (trailingMinor F) ↔
      Function.Bijective (leadingMinor (swapFrame F)) := by
  have h₁ (h : Function.Bijective (leadingMinor (swapFrame F))) :
      Function.Injective (trailingMinor F) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have hfirst : (F.left (0,0,v)).1 = 0 := by
      funext j
      obtain ⟨u,hu⟩ := h.2 (unitRow j)
      have hp := F.dual (0,0,v) (u,0,0)
      change ((F.right (u,0,0)).1) = unitRow j at hu
      change (F.left (0,0,v)).2.2 = 0 at hv
      simpa [exposureDot,blockPair,hu,hv,empty_middle,dot_unit,dot,rowFunctional_apply] using hp
    have hzero : F.left (0,0,v) = 0 :=
      Prod.ext hfirst (Prod.ext (empty_middle _) hv)
    rw [← F.left.map_zero] at hzero
    exact congrArg (fun u : ExposureRows J (Fin 0) Z K => u.2.2) (F.left.injective hzero)
  have h₂ (h : Function.Bijective (trailingMinor F)) :
      Function.Injective (leadingMinor (swapFrame F)) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    have hlast : (F.right (u,0,0)).2.2 = 0 := by
      funext z
      obtain ⟨v,hv⟩ := h.2 (unitRow z)
      have hp := F.dual (0,0,v) (u,0,0)
      change (F.left (0,0,v)).2.2 = unitRow z at hv
      change (F.right (u,0,0)).1 = 0 at hu
      simpa [exposureDot,blockPair,hu,hv,empty_middle,dot,rowFunctional_apply,unitRow,ite_mul] using hp
    have hzero : F.right (u,0,0) = 0 := Prod.ext hu (Prod.ext (empty_middle _) hlast)
    rw [← F.right.map_zero] at hzero
    exact congrArg Prod.fst (F.right.injective hzero)
  exact ⟨fun h => ⟨h₂ h,Finite.injective_iff_surjective.mp (h₂ h)⟩,
    fun h => ⟨h₁ h,Finite.injective_iff_surjective.mp (h₁ h)⟩⟩

/-- The bottom block is read in reverse row order. A single choice of
columns makes all trailing minors invertible in both original
matrices after the ordinary and release phases. -/
theorem common_bottom_order {k : ℕ} (F : ExposedFrame J (Fin 0) (Fin k) K)
    (hCut : Function.Bijective (leadingMinor (swapFrame F)))
    (hEq : ∀ v, (F.left (0,0,v)).2.2 = (F.right (0,0,v)).2.2) :
    let P (j : Fin k) : Rows (Fin k) K := fun z => (F.left (0,0,unitRow z)).2.2 j
    let Q (j : Fin k) : Rows (Fin k) K := fun z => (F.right (0,0,unitRow z)).2.2 j
    ∃ order : Fin k → Fin k, OrderedPrefix P le_rfl order ∧ OrderedPrefix Q le_rfl order := by
  let P (j : Fin k) : Rows (Fin k) K := fun z => (F.left (0,0,unitRow z)).2.2 j
  let Q (j : Fin k) : Rows (Fin k) K := fun z => (F.right (0,0,unitRow z)).2.2 j
  have hs : synthRows P = readBottomZ (swapFrame F) := by
    ext u v
    simp [P,synthRows_apply,readBottomZ,rowFunctional_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  let B := LinearEquiv.ofBijective (trailingMinor F) ((paired_complementary_minor F).mpr hCut)
  let T := protectedReader (swapFrame F) B (fun _ => rfl)
  have hS : Function.Surjective (synthRows P) := by
    rw [hs,← protectedReader_toLinearMap (swapFrame F) B (fun _ => rfl)]
    exact T.surjective
  obtain ⟨order,ho⟩ := orderedBottomMinors P hS
  have hPQ : P = Q := by funext j z; exact congrFun (hEq _) _
  exact ⟨order,ho,hPQ ▸ ho⟩

end BottomCompletion

section MatrixRead

variable {N : Type} [Fintype N] [DecidableEq N]

private theorem splitRows_topUnit (rows : J ⊕ (I ⊕ Z) ≃ N) (j : J) :
    (splitRows rows).symm (unitRow j,0,0) =
      (unitRow (rows (.inl j)) : Rows N K) := by
  funext n
  obtain ⟨n,rfl⟩ := rows.surjective n
  rcases n with j' | (i | z) <;> simp [splitRows,unitRow,rows.injective.eq_iff]

private theorem splitRows_bottomUnit (rows : J ⊕ (I ⊕ Z) ≃ N) (z : Z) :
    (splitRows rows).symm (0,0,unitRow z) =
      (unitRow (rows (.inr (.inr z))) : Rows N K) := by
  funext n
  obtain ⟨n,rfl⟩ := rows.surjective n
  rcases n with j | (i | z') <;> simp [splitRows,unitRow,rows.injective.eq_iff]

/-- Equality of the two exposed blocks in the frame is exactly
entrywise equality of the rows seen in the original matrices.
The statement is independent of the chosen column ordering. -/
theorem sameHistory_iff_read_rows (rows columns : J ⊕ (I ⊕ Z) ≃ N)
    (P Q : PairedMatrices N K) :
    SameHistory (exposeMatrix rows columns P) (exposeMatrix rows columns Q) ↔
    ((∀ j : J, P.val.1 (rows (.inl j)) = Q.val.1 (rows (.inl j)) ∧
      P.val.2 (rows (.inl j)) = Q.val.2 (rows (.inl j))) ∧
     (∀ z : Z, P.val.1 (rows (.inr (.inr z))) = Q.val.1 (rows (.inr (.inr z))) ∧
       P.val.2 (rows (.inr (.inr z))) = Q.val.2 (rows (.inr (.inr z))))) := by
  let L₁ := (exposeMatrix rows columns P).left
  let L₂ := (exposeMatrix rows columns Q).left
  let R₁ := (exposeMatrix rows columns P).right
  let R₂ := (exposeMatrix rows columns Q).right
  have hl (u : ExposureRows J I Z K) :
      L₂ u = L₁ u ↔ rowSynthesis Q.val.1 ((splitRows rows).symm u) =
        rowSynthesis P.val.1 ((splitRows rows).symm u) :=
    (splitRows columns).injective.eq_iff
  have hr (u : ExposureRows J I Z K) :
      R₂ u = R₁ u ↔ rowSynthesis Q.val.2 ((splitRows rows).symm u) =
        rowSynthesis P.val.2 ((splitRows rows).symm u) :=
    (splitRows columns).injective.eq_iff
  have heTop (M N' : ExposureRows J I Z K ≃ₗ[K] ExposureRows J I Z K) :
      (∀ u, M (u,0,0) = N' (u,0,0)) ↔ ∀ j, M (unitRow j,0,0) = N' (unitRow j,0,0) := by
    constructor
    · exact fun h j => h (unitRow j)
    · intro h u
      have he : (u,0,0) = ∑ j, u j • (unitRow j,0,0 : ExposureRows J I Z K) := by
        apply Prod.ext
        · funext j
          simp [Finset.sum_apply,unitRow,Pi.smul_apply,smul_eq_mul,mul_ite,eq_comm]
        · simp
      rw [he,map_sum,map_sum]
      simp only [map_smul,h]
  have heBottom (M N' : ExposureRows J I Z K ≃ₗ[K] ExposureRows J I Z K) :
      (∀ u, M (0,0,u) = N' (0,0,u)) ↔ ∀ z, M (0,0,unitRow z) = N' (0,0,unitRow z) := by
    constructor
    · exact fun h z => h (unitRow z)
    · intro h u
      have he : (0,0,u) = ∑ z, u z • (0,0,unitRow z : ExposureRows J I Z K) := by
        apply Prod.ext
        · simp
        · apply Prod.ext
          · simp
          · funext z
            simp [Finset.sum_apply,unitRow,Pi.smul_apply,smul_eq_mul,mul_ite,eq_comm]
      rw [he,map_sum,map_sum]
      simp only [map_smul,h]
  change ((∀ u, L₂ (u,0,0) = L₁ (u,0,0)) ∧ _ ∧ _ ∧ _) ↔ _
  rw [heTop L₂ L₁,heBottom L₂ L₁,heTop R₂ R₁,heBottom R₂ R₁]
  simp only [hl,hr,splitRows_topUnit,splitRows_bottomUnit,rowSynthesis_unit]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨fun j => ⟨(h₁ j).symm,(h₃ j).symm⟩,fun z => ⟨(h₂ z).symm,(h₄ z).symm⟩⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun j => (h₁ j).1.symm,fun z => (h₂ z).1.symm,
      fun j => (h₁ j).2.symm,fun z => (h₂ z).2.symm⟩

theorem splitRows_middleUnit (rows : J ⊕ (I ⊕ Z) ≃ N) (i : I) :
    (splitRows rows).symm (0,unitRow i,0) =
      (unitRow (rows (.inr (.inl i))) : Rows N K) := by
  funext n
  obtain ⟨n,rfl⟩ := rows.surjective n
  rcases n with j | (i' | z) <;> simp [splitRows,unitRow,rows.injective.eq_iff]

theorem expose_left_middle (rows columns : J ⊕ (I ⊕ Z) ≃ N) (P : PairedMatrices N K) (i : I) :
    (exposeMatrix rows columns P).left (0,unitRow i,0) =
      splitRows columns (P.val.1 (rows (.inr (.inl i)))) := by
  change splitRows columns (rowSynthesis P.val.1 ((splitRows rows).symm (0,unitRow i,0))) = _
  rw [splitRows_middleUnit,rowSynthesis_unit]

theorem expose_right_middle (rows columns : J ⊕ (I ⊕ Z) ≃ N) (P : PairedMatrices N K) (i : I) :
    (exposeMatrix rows columns P).right (0,unitRow i,0) =
      splitRows columns (P.val.2 (rows (.inr (.inl i)))) := by
  change splitRows columns (rowSynthesis P.val.2 ((splitRows rows).symm (0,unitRow i,0))) = _
  rw [splitRows_middleUnit,rowSynthesis_unit]

private theorem splitRows_top_expand (rows : J ⊕ (I ⊕ Z) ≃ N) (u : Rows J K) :
    (splitRows rows).symm (u,0,0) =
      ∑ j, u j • (unitRow (rows (.inl j)) : Rows N K) := by
  have he : (u,0,0 : ExposureRows J I Z K) = ∑ j, u j • (unitRow j,0,0 : ExposureRows J I Z K) := by
    apply Prod.ext
    · funext j
      simp [Finset.sum_apply,unitRow,Pi.smul_apply,smul_eq_mul,mul_ite,eq_comm]
    · simp
  nth_rw 1 [he]
  rw [map_sum]
  simp only [map_smul,splitRows_topUnit]

theorem expose_left_top_eval (rows columns : J ⊕ (I ⊕ Z) ≃ N)
    (P : PairedMatrices N K) (u : Rows J K) :
    (splitRows columns).symm ((exposeMatrix rows columns P).left (u,0,0)) =
      ∑ j, u j • P.val.1 (rows (.inl j)) := by
  change (splitRows columns).symm
    (splitRows columns (rowSynthesis P.val.1 ((splitRows rows).symm (u,0,0)))) = _
  rw [LinearEquiv.symm_apply_apply,splitRows_top_expand,map_sum]
  simp only [map_smul,rowSynthesis_unit]

theorem expose_right_top_eval (rows columns : J ⊕ (I ⊕ Z) ≃ N)
    (P : PairedMatrices N K) (u : Rows J K) :
    (splitRows columns).symm ((exposeMatrix rows columns P).right (u,0,0)) =
      ∑ j, u j • P.val.2 (rows (.inl j)) := by
  change (splitRows columns).symm
    (splitRows columns (rowSynthesis P.val.2 ((splitRows rows).symm (u,0,0)))) = _
  rw [LinearEquiv.symm_apply_apply,splitRows_top_expand,map_sum]
  simp only [map_smul,rowSynthesis_unit]

private theorem splitRows_bottom_expand (rows : J ⊕ (I ⊕ Z) ≃ N) (u : Rows Z K) :
    (splitRows rows).symm (0,0,u) =
      ∑ j, u j • (unitRow (rows (.inr (.inr j))) : Rows N K) := by
  have he : (0,0,u : ExposureRows J I Z K) = ∑ j, u j • (0,0,unitRow j : ExposureRows J I Z K) := by
    apply Prod.ext
    · simp
    · apply Prod.ext
      · simp
      · funext j
        simp [Finset.sum_apply,unitRow,Pi.smul_apply,smul_eq_mul,mul_ite,eq_comm]
  nth_rw 1 [he]
  rw [map_sum]
  simp only [map_smul,splitRows_bottomUnit]

theorem expose_left_bottom_eval (rows columns : J ⊕ (I ⊕ Z) ≃ N)
    (P : PairedMatrices N K) (u : Rows Z K) :
    (splitRows columns).symm ((exposeMatrix rows columns P).left (0,0,u)) =
      ∑ j, u j • P.val.1 (rows (.inr (.inr j))) := by
  change (splitRows columns).symm
    (splitRows columns (rowSynthesis P.val.1 ((splitRows rows).symm (0,0,u)))) = _
  rw [LinearEquiv.symm_apply_apply,splitRows_bottom_expand,map_sum]
  simp only [map_smul,rowSynthesis_unit]

theorem expose_right_bottom_eval (rows columns : J ⊕ (I ⊕ Z) ≃ N)
    (P : PairedMatrices N K) (u : Rows Z K) :
    (splitRows columns).symm ((exposeMatrix rows columns P).right (0,0,u)) =
      ∑ j, u j • P.val.2 (rows (.inr (.inr j))) := by
  change (splitRows columns).symm
    (splitRows columns (rowSynthesis P.val.2 ((splitRows rows).symm (0,0,u)))) = _
  rw [LinearEquiv.symm_apply_apply,splitRows_bottom_expand,map_sum]
  simp only [map_smul,rowSynthesis_unit]

end MatrixRead
end
end BasisExchange.RB
