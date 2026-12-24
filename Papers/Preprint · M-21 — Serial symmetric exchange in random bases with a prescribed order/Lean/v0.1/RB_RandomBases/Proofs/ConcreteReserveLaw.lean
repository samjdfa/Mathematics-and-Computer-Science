import RB_RandomBases.Proofs.ConcreteBottomLaw

namespace BasisExchange.RB

open scoped BigOperators Classical

noncomputable section

variable {K I L R : Type} [Field K] [Fintype K] [Fintype I] [Fintype L] [Fintype R]

abbrev BottomSample := BlockPair K (Rows I K) (Rows (L ⊕ R) K)

def leadingA (b : BottomSample (K := K) (I := I) (L := L) (R := R)) :
    L → Rows I K := fun j i => b.bottom (unitRow i) (Sum.inl j)

def trailingA (b : BottomSample (K := K) (I := I) (L := L) (R := R)) :
    R → Rows I K := fun j i => b.bottom (unitRow i) (Sum.inr j)

def leadingB (b : BottomSample (K := K) (I := I) (L := L) (R := R)) :
    I → Rows L K := fun i j => b.dual (unitRow (Sum.inl j)) i

def trailingB (b : BottomSample (K := K) (I := I) (L := L) (R := R)) :
    I → Rows R K := fun i j => b.dual (unitRow (Sum.inr j)) i

private theorem complete_of_bottom (b : BottomSample (K := K) (I := I) (L := L) (R := R)) (i : I) :
    synthRows (leadingA b) (leadingB b i) + synthRows (trailingA b) (trailingB b i) =
      unitRow i := by
  funext a
  have h := congrFun (b.normalized (unitRow a)) i
  have hsum : (∑ j : L ⊕ R, b.bottom (unitRow a) j • unitRow j) = b.bottom (unitRow a) := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,unitRow,smul_eq_mul,mul_ite,eq_comm]
  rw [← hsum,map_sum] at h
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_sum_type] at h
  simp only [synthRows_apply,Pi.add_apply,Finset.sum_apply, Pi.smul_apply,smul_eq_mul,
    leadingA,leadingB,trailingA,trailingB]
  have he : unitRow a i = (unitRow i : Rows I K) a := by
    simp [unitRow, eq_comm]
  simpa only [mul_comm,he] using h

abbrev GoodTail (I R K : Type) [Fintype R] [Field K] := {a : R → Rows I K //
  Function.Surjective (synthRows a)}

abbrev GoodMatrixBottom (I L R K : Type) [Fintype L] [Fintype R] [Fintype I]
    [Fintype K] [Field K] :=
  {b : BottomSample (K := K) (I := I) (L := L) (R := R) //
    Function.Surjective (synthRows (trailingA b))}

/-- Transposing the coefficient arrays identifies normalized bottom
pairs on the good-tail event with the product-law sample space. -/
def reserveSampleEquiv :
    GoodMatrixBottom I L R K ≃ GoodBottomSamples
      (fun A : L → Rows I K => synthRows A)
      (fun B : GoodTail I R K => synthRows B.val) (unitRow : I → Rows I K) := by
  let toSample (b : GoodMatrixBottom I L R K) :
      GoodBottomSamples (fun A : L → Rows I K => synthRows A)
      (fun B : GoodTail I R K => synthRows B.val) (unitRow : I → Rows I K) :=
    ⟨leadingA b.val,⟨trailingA b.val,b.property⟩,
      ⟨fun i => (leadingB b.val i,trailingB b.val i),complete_of_bottom b.val⟩⟩
  let fromSample (s : GoodBottomSamples (fun A : L → Rows I K => synthRows A)
      (fun B : GoodTail I R K => synthRows B.val) (unitRow : I → Rows I K)) :
      GoodMatrixBottom I L R K := by
    let a : Rows I K →ₗ[K] Rows (L ⊕ R) K := synthRows fun i =>
      Sum.elim (fun j => s.1 j i) (fun j => s.2.1.val j i)
    let b : Rows (L ⊕ R) K →ₗ[K] Rows I K := LinearMap.pi fun i =>
      rowFunctional (Sum.elim (s.2.2.val i).1 (s.2.2.val i).2)
    have hor : b.comp a = LinearMap.id := by
      have he (i : I) : a (unitRow i) = Sum.elim (fun j => s.1 j i) (fun j => s.2.1.val j i) := by
        simp [a,synthRows_apply,unitRow,ite_smul]
      ext u
      have hunit (i : I) : b (a (unitRow i)) = unitRow i := by
        rw [he]
        funext j
        have hc := congrFun (s.2.2.property j) i
        simp only [Pi.add_apply,synthRows_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hc
        have hs : (unitRow j : Rows I K) i = unitRow i j := by simp [unitRow,eq_comm]
        simpa [b,rowFunctional_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hs,mul_comm]
          using hc
      have hu : ∑ i, u i • unitRow i = u := by
        funext i
        simp [Finset.sum_apply, Pi.smul_apply, unitRow, smul_eq_mul,mul_ite,eq_comm]
      calc
        b (a u) = b (a (∑ i, u i • unitRow i)) := by rw [hu]
        _ = u := by simp [map_sum,map_smul,hunit,hu]
    let sample : BottomSample (K := K) (I := I) (L := L) (R := R) :=
      ⟨a,b,fun u => congrFun (congrArg (fun F : Rows I K →ₗ[K] Rows I K =>
        (F : Rows I K → Rows I K)) hor) u⟩
    have hA : trailingA sample = s.2.1.val := by
      funext j i
      simp [trailingA,sample,a,synthRows_apply,unitRow,ite_smul]
    exact ⟨sample,by rw [hA]; exact s.2.1.property⟩
  refine ⟨toSample,fromSample,?_ ,?_⟩
  · intro d
    apply Subtype.ext
    have hA : (fromSample (toSample d)).val.bottom = d.val.bottom := by
      ext u j
      dsimp [fromSample,toSample]
      have hu : ∑ i, u i • unitRow i = u := by
        funext i
        simp [Finset.sum_apply, Pi.smul_apply, unitRow, smul_eq_mul,mul_ite,eq_comm]
      have he := congrFun (congrArg d.val.bottom hu) j
      rw [map_sum] at he
      cases j <;> simpa [synthRows_apply,leadingA,trailingA,map_smul,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul] using he
    have hB : (fromSample (toSample d)).val.dual = d.val.dual := by
      ext u j
      dsimp [fromSample,toSample]
      have hu : ∑ i : L ⊕ R, u i • unitRow i = u := by
        funext i
        simp [Finset.sum_apply, Pi.smul_apply, unitRow, smul_eq_mul,mul_ite,eq_comm]
      have he := congrFun (congrArg d.val.dual hu) j
      rw [map_sum] at he
      simpa [rowFunctional_apply,leadingB,trailingB,map_smul,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul,Fintype.sum_sum_type,mul_comm] using he
    cases fromSample (toSample d) with
    | mk e ho =>
      cases d with
      | mk d ho' =>
        cases e
        cases d
        cases hA
        cases hB
        rfl
  · rintro ⟨a,b,c⟩
    have hA : (toSample (fromSample ⟨a,b,c⟩)).1 = a := by
      funext j i
      simp [toSample,fromSample,leadingA,synthRows_apply,unitRow,ite_smul]
    have hB : (toSample (fromSample ⟨a,b,c⟩)).2.1 = b := by
      apply Subtype.ext
      funext j i
      simp [toSample,fromSample,trailingA,synthRows_apply,unitRow,ite_smul]
    apply Sigma.ext hA
    cases hA
    apply heq_of_eq
    apply Sigma.ext hB
    cases hB
    apply heq_of_eq
    apply Subtype.ext
    funext i
    apply Prod.ext
    · funext j
      simp [toSample,fromSample,leadingB,rowFunctional_unit]
    · funext j
      simp [toSample,fromSample,trailingB,rowFunctional_unit]

/-- The leading entries in the actual bottom pair are jointly uniform
once the trailing A block has full row rank. -/
theorem concrete_leading_pair_uniform
    [Fintype (Σ t : GoodTail I R K, I → LinearMap.ker (synthRows t.val))]
    [Nonempty (Σ t : GoodTail I R K, I → LinearMap.ker (synthRows t.val))]
    (E : (L → Rows I K) × (I → Rows L K) → Prop) :
    (Nat.card {b : GoodMatrixBottom I L R K // E (leadingA b.val,leadingB b.val)} : ℝ) /
      Nat.card (GoodMatrixBottom I L R K) =
    (Nat.card {v // E v} : ℝ) / Nat.card ((L → Rows I K) × (I → Rows L K)) := by
  let e := reserveSampleEquiv (K := K) (I := I) (L := L) (R := R)
  let f := e.trans (leadingProduct (fun A : L → Rows I K => synthRows A)
    (fun t : GoodTail I R K => synthRows t.val) (fun t => t.property) (unitRow : I → Rows I K))
  exact uniform_first_factor f E

end
end BasisExchange.RB
