import OrientationPapers.RealSpanRules

namespace Papers.RealRadon

open scoped BigOperators

variable {d n : ℕ}

private def oneReplacement (i : Fin d) (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun r j => if j=i then v r else if r=j then 1 else 0

private theorem determinant_oneReplacement (i : Fin d) (v : Fin d → ℝ) :
    (oneReplacement i v).det=v i := by
  classical
  rw [Matrix.det_apply,Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · simp only [Equiv.Perm.one_apply,Equiv.Perm.sign_one,one_smul,oneReplacement,if_pos rfl]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ ne
      simp [ne]
    · simp
  · intro σ _ ne
    obtain ⟨j,hj,move⟩ : ∃ j, j≠i ∧ σ j≠j := by
      by_contra! no
      apply ne
      ext a
      by_cases ai : a=i
      · subst a
        by_contra off
        have fixed : σ (σ i)=σ i := no (σ i) off
        exact off (σ.injective fixed)
      · exact no a ai
    have z : oneReplacement i v (σ j) j=0 := by simp [oneReplacement,hj,move]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) z,smul_zero]
  · simp

def replaceMatrixColumn (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun r j => if j=i then A.mulVec v r else A r j

/-- Replacing column i by a linear combination multiplies the
determinant by its i-th coefficient. The other permutation terms
of the elementary replacement matrix vanish individually. -/
theorem real_det_replaceColumn (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v : Fin d → ℝ) :
    (replaceMatrixColumn A i v).det=A.det*v i := by
  have mul : replaceMatrixColumn A i v=A*oneReplacement i v := by
    ext r j
    by_cases e : j=i
    · subst j
      simp [replaceMatrixColumn,Matrix.mulVec,dotProduct,Matrix.mul_apply,oneReplacement]
    · rw [replaceMatrixColumn,if_neg e,Matrix.mul_apply,Finset.sum_eq_single j]
      · simp [oneReplacement,e]
      · intro k _ no
        simp [oneReplacement,e,no]
      · simp
  rw [mul,Matrix.det_mul,determinant_oneReplacement]

theorem real_det_replace_smaller (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v : Fin d → ℝ)
    (nonzero : A.det≠0) (positive : 0<v i) (proper : v i<1) :
    (replaceMatrixColumn A i v).det≠0 ∧ |(replaceMatrixColumn A i v).det|<|A.det| := by
  rw [real_det_replaceColumn,abs_mul,abs_of_pos positive]
  exact ⟨mul_ne_zero nonzero (ne_of_gt positive),by
    simpa using mul_lt_mul_of_pos_left proper (abs_pos.mpr nonzero)⟩

/-- A distinct section point lying in a normalized independent
simplex has every barycentric coordinate strictly below one,
including when the point lies on a proper face. -/
theorem real_barycentric_coordinate_lt_one {V : Type} [AddCommGroup V] [Module ℝ V]
    (C : Fin n → V) (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ j, ℓ (C j)=1)
    (distinct : Function.Injective C) (B : Finset (Fin n)) (p : Fin n) (missing : p∉B)
    (x : Fin n → ℝ) (xp : NonnegativeOn B x) (eq : combination C x=C p) (i : Fin n) :
    x i<1 := by
  classical
  have sum : ∑ j, x j=1 := by rw [← section_evaluation C ℓ norm,eq,norm]
  have le : x i≤1 := by
    rw [← sum]
    exact Finset.single_le_sum (fun j _ => xp.2 j) (Finset.mem_univ i)
  by_contra! no
  have one := le_antisymm le no
  have rest : (∑ j ∈ Finset.univ.erase i, x j)=0 := by
    have eq := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    rw [sum,one] at eq
    linarith
  have other (j : Fin n) (hj : j≠i) : x j=0 := by
    have h := Finset.single_le_sum (fun a (_ : a∈Finset.univ.erase i) => xp.2 a)
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
    rw [rest] at h
    exact le_antisymm h (xp.2 j)
  have xEq : x=vertexWeight i := by
    funext j
    by_cases e : j=i
    · simp [vertexWeight,e,one]
    · simp [vertexWeight,e,other j e]
  have iB := xp.1 ((mem_weightSupport _ _).mpr (by simp [one] : x i≠0))
  rw [xEq,vertexWeight_value] at eq
  exact missing (distinct eq ▸ iB)

/-- Inserting another section point into a basis uses precisely
the circuit supported on that point and the positive coefficients
of its unique conic representation. -/
theorem real_barycentric_circuit {V : Type} [AddCommGroup V] [Module ℝ V]
    (C : Fin n → V) (B : Finset (Fin n)) (ind : FaceIndependent C B)
    (p : Fin n) (missing : p∉B) (x : Fin n → ℝ)
    (xp : NonnegativeOn B x) (eq : combination C x=C p) :
    ∃ v, RealCircuit C (insert p (weightSupport x)) ∧ RayRelation C (insert p (weightSupport x)) v := by
  classical
  let v := vertexWeight p-x
  have x0 : x p=0 := by
    by_contra no
    exact missing (xp.1 ((mem_weightSupport _ _).mpr no))
  have v1 : v p=1 := by simp [v,vertexWeight,Pi.sub_apply,x0]
  have relation : weightSupport v=insert p (weightSupport x) := by
    ext j
    by_cases e : j=p
    · simp [e,v1]
    · simp [v,vertexWeight,Pi.sub_apply,e]
  have null : combination C v=0 := by rw [v,map_sub,vertexWeight_value,eq,sub_self]
  have fromBasis (w : Fin n → ℝ) (ws : weightSupport w⊆insert p (weightSupport x))
      (zero : combination C w=0) : w=w p • v := by
    let strip := removeWeight p w+w p • x
    have sup : weightSupport strip⊆B := by
      intro j hj
      by_contra notB
      have rem : removeWeight p w j=0 := by
        by_cases e : j=p
        · simp [removeWeight_apply,e]
        · have no : w j=0 := by
            by_contra h
            have in := ws ((mem_weightSupport _ _).mpr h)
            exact notB (xp.1 ((Finset.mem_insert.mp in).resolve_left e))
          simp [removeWeight_apply,e,no]
      have xj : x j=0 := by by_contra h; exact notB (xp.1 ((mem_weightSupport _ _).mpr h))
      exact (mem_weightSupport _ _).mp hj (by simp [strip,Pi.add_apply,Pi.smul_apply,rem,xj])
    have lift : combination C strip=0 := by
      rw [strip,map_add,map_smul,eq,add_comm,← removed_combination p w,zero]
    have gone := ind strip sup lift
    funext j
    have z := congrFun gone j
    change w j-w p*vertexWeight p j+w p*x j=0 at z
    change w j=w p*(vertexWeight p j-x j)
    linarith only [z]
  refine ⟨v,⟨?_ ,?_⟩,⟨relation,fun e => by simp [e] at v1,null⟩⟩
  · intro independent
    have h := congrFun (independent v relation.le null) p
    simp [v1] at h
  · intro F strict w ws wz
    have same := fromBasis w (ws.trans strict.le) wz
    obtain ⟨j,jC,jF⟩ : ∃ j∈insert p (weightSupport x), j∉F := by
      by_contra! h
      exact (not_le_of_gt (Finset.card_lt_card strict)) (Finset.card_le_card h)
    have w0 : w j=0 := by by_contra h; exact jF (ws ((mem_weightSupport _ _).mpr h))
    have nz : v j≠0 := (mem_weightSupport _ _).mp (relation.symm ▸ jC)
    have check := congrFun same j
    change w j=w p*v j at check
    rw [w0] at check
    have wp := (mul_eq_zero.mp check.symm).resolve_right nz
    simp [same,wp]

end Papers.RealRadon
