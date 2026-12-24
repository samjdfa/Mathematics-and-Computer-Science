import OrientationPapers.RealGenericFan

namespace Papers.RealRadon

open scoped BigOperators

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

private theorem finite_support_diff {S : Finset (Fin n)} {a b : Fin n → ℝ}
    (ha : weightSupport a⊆S) (hb : weightSupport b⊆S) :
    weightSupport (a-b)⊆S := supported_sub ha hb

private theorem support_killed {S : Finset (Fin n)} {v : Fin n → ℝ}
    (h : weightSupport v⊆S) (j : Fin n) (zero : v j=0) :
    weightSupport v⊆S.erase j := by
  intro i hi
  exact Finset.mem_erase.mpr ⟨fun e => (mem_weightSupport _ _).mp hi (e.symm ▸ zero),h hi⟩

/-- If a deleted face is independent, a nonzero relation in the
enlarged face has nonzero coefficient on the deleted vertex and
spans the whole kernel in that face. -/
theorem kernel_from_one_deletion (C : Fin n → V) (S : Finset (Fin n)) (p : Fin n)
    (ind : FaceIndependent C (S.erase p)) (r : Fin n → ℝ)
    (rS : weightSupport r⊆S) (r0 : combination C r=0) (rNz : r≠0) :
    r p≠0 ∧ ∀ v, weightSupport v⊆S → combination C v=0 → v=(v p/r p) • r := by
  have active : r p≠0 := fun zero => rNz (ind r (support_killed rS p zero) r0)
  refine ⟨active,?_⟩
  intro v vs zero
  let a := d
  let t := v p/r p
  let z := v-t • r
  have zp : z p=0 := by
    change v p-(v p/r p)*r p=0
    rw [div_mul_cancel₀ _ active,sub_self]
  have zs : weightSupport z⊆S := finite_support_diff vs ((support_scaled _ _).trans rS)
  have null : combination C z=0 := by simp [z,map_sub,map_smul,zero,r0]
  exact sub_eq_zero.mp (ind z (support_killed zs p zp) null)

private theorem positive_in_unmarked_slots (C : Fin n → V) (S : Finset (Fin n))
    (p : Fin n) (hp : p∈S) (v : Fin n → ℝ) (vp : NonnegativeOn (S.erase p) v)
    (generic : ∀ T : Finset (Fin n), T.card+1<S.card → ¬InCone C T (combination C v)) :
    ∀ j∈S.erase p, 0<v j := by
  intro j hj
  by_contra! no
  have j0 := le_antisymm no (vp.2 j)
  let T := (S.erase p).erase j
  have support := support_killed vp.1 j j0
  have shorter : T.card+1<S.card := by
    have s₁ := Finset.card_erase_of_mem hp
    have s₂ := Finset.card_erase_of_mem hj
    have sz : 0<(S.erase p).card := Finset.card_pos.mpr ⟨j,hj⟩
    dsimp [T]
    omega
  exact generic T shorter ⟨v,⟨support,vp.2⟩,rfl⟩

/-- At a generic point all nonnegative representations on a
one-relation enlarged face form a nondegenerate interval.
Exactly two deleted faces contain the point. The signs of the
unique dependence at the two deleted vertices are opposite. -/
theorem real_circuit_two_endpoints (C : Fin n → V) (ℓ : V →ₗ[ℝ] ℝ) (norm : ∀ e, ℓ (C e)=1)
    (S : Finset (Fin n)) (e₀ : Fin n) (eS : e₀∈S)
    (basis : FaceIndependent C (S.erase e₀)) (q : V)
    (first : InCone C (S.erase e₀) q)
    (generic : ∀ F : Finset (Fin n), F.card+1<S.card → ¬InCone C F q)
    (w : Fin n → ℝ) (ws : weightSupport w⊆S) (wzero : combination C w=0) (wnz : w≠0) :
    ∃ e₁∈S, e₁≠e₀ ∧ FaceIndependent C (S.erase e₁) ∧ w e₀*w e₁<0 ∧
      ∀ e∈S, InCone C (S.erase e) q ↔ e=e₀ ∨ e=e₁ := by
  classical
  obtain ⟨a,asup,qa⟩ := first
  have a0 : a e₀=0 := by
    by_contra ne
    exact Finset.not_mem_erase e₀ S (asup.1 ((mem_weightSupport _ _).mpr ne))
  have strict (i : Fin n) (hi : i∈S.erase e₀) : 0<a i :=
    positive_in_unmarked_slots C S e₀ eS a asup
      (fun F h => by simpa [qa] using generic F h) i hi
  have w0 := (kernel_from_one_deletion C S e₀ basis w ws wzero wnz).1
  let r := if 0<w e₀ then w else -w
  have rS : weightSupport r⊆S := by
    by_cases h : 0<w e₀
    · simpa [r,h] using ws
    · intro j hj
      have nz := (mem_weightSupport _ _).mp hj
      exact ws ((mem_weightSupport _ _).mpr (by simpa [r,h,Pi.neg_apply] using nz))
  have r0 : combination C r=0 := by
    by_cases h : 0<w e₀ <;> simp [r,h,wzero]
  have rp : 0<r e₀ := by
    by_cases h : 0<w e₀
    · simpa [r,h] using h
    · have h' : w e₀<0 := lt_of_le_of_ne (le_of_not_gt h) w0
      simp [r,h,h']
  have scalar := (kernel_from_one_deletion C S e₀ basis r rS r0
    (fun h => (ne_of_gt rp) (congrFun h e₀))).2
  let N := negatives r
  have someNegative : N.Nonempty := by
    by_contra! no
    have nonnegative (i : Fin n) : 0≤r i := by
      by_contra! h
      exact no i (by simpa [N,negatives] using h)
    have sum : (∑ i, r i)=0 := by rw [← section_evaluation C ℓ norm,r0,map_zero]
    have le := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => nonnegative j) (Finset.mem_univ e₀)
    linarith
  have noN : N.toList≠[] := by
    obtain ⟨j,hj⟩ := someNegative
    have e := Finset.mem_toList.mpr hj
    intro eq
    simp [eq] at e
  obtain ⟨e₁,eN,smallest⟩ := least_list N.toList (fun j => a j/(-r j)) noN
  have neg : r e₁<0 := by simpa [N,negatives] using Finset.mem_toList.mp eN
  have ne : e₁≠e₀ := fun e => (not_lt_of_ge rp.le) (e ▸ neg)
  have e₁S := rS ((mem_weightSupport _ _).mpr (ne_of_lt neg))
  let t := a e₁/(-r e₁)
  have tp : 0<t := div_pos (strict e₁ (Finset.mem_erase.mpr ⟨ne,e₁S⟩)) (neg_pos.mpr neg)
  let b := a+t • r
  have b0 : b e₁=0 := by
    change a e₁+(a e₁/(-r e₁))*r e₁=0
    have eq := div_mul_cancel₀ (a e₁) (ne_of_gt (neg_pos.mpr neg))
    rw [mul_neg] at eq
    linarith
  have bS : weightSupport b⊆S :=
    (support_added a (t • r)).trans
      (Finset.union_subset (asup.1.trans (Finset.erase_subset _ _)) ((support_scaled _ _).trans rS))
  have bp (i : Fin n) : 0≤b i := by
    by_cases hi : r i<0
    · have minimum := smallest i (Finset.mem_toList.mpr (by simp [N,negatives,hi]))
      have le := (le_div_iff₀ (neg_pos.mpr hi)).mp minimum
      change 0≤a i+t*r i
      linarith
    · exact add_nonneg (asup.2 i) (mul_nonneg tp.le (le_of_not_gt hi))
  have bq : combination C b=q := by rw [b,map_add,map_smul,qa,r0,smul_zero,add_zero]
  have bSupport := support_killed bS e₁ b0
  have bStrict (i : Fin n) (hi : i∈S.erase e₁) : 0<b i :=
    positive_in_unmarked_slots C S e₁ e₁S b ⟨bSupport,bp⟩
      (fun F h => by simpa [bq] using generic F h) i hi
  have nextBasis : FaceIndependent C (S.erase e₁) := by
    intro v vs zero
    have eq := scalar v (vs.trans (Finset.erase_subset _ _)) zero
    have v0 : v e₁=0 := by
      by_contra ne
      exact Finset.not_mem_erase e₁ S (vs ((mem_weightSupport _ _).mpr ne))
    have h := congrFun eq e₁
    change v e₁=v e₀/r e₀*r e₁ at h
    rw [v0] at h
    have c0 := (mul_eq_zero.mp h.symm).resolve_right (ne_of_lt neg)
    rw [eq,c0,zero_smul]
  have sign : w e₀*w e₁<0 := by
    by_cases h : 0<w e₀
    · exact mul_neg_of_pos_of_neg h (by simpa [r,h] using neg)
    · have wNeg : w e₀<0 := lt_of_le_of_ne (le_of_not_gt h) w0
      have wPos : 0<w e₁ := by simpa [r,h] using neg
      exact mul_neg_of_neg_of_pos wNeg wPos
  refine ⟨e₁,e₁S,ne,nextBasis,sign,?_⟩
  intro e eS
  constructor
  · rintro ⟨v,vs,ve⟩
    let d := v-a
    have ds : weightSupport d⊆S :=
      finite_support_diff (vs.1.trans (Finset.erase_subset _ _)) (asup.1.trans (Finset.erase_subset _ _))
    have dz : combination C d=0 := by simp [d,map_sub,ve,qa]
    let s := d e₀/r e₀
    have scale : d=s • r := scalar d ds dz
    have s0 : 0≤s := by
      have dn : 0≤d e₀ := by simpa [d,Pi.sub_apply,a0] using vs.2 e₀
      exact div_nonneg dn rp.le
    have coords (j : Fin n) : v j=a j+s*r j := by
      have h := congrFun scale j
      change v j-a j=s*r j at h
      linarith
    have st : s≤t := by
      have h := vs.2 e₁
      rw [coords e₁] at h
      exact (le_div_iff₀ (neg_pos.mpr neg)).mpr (by linarith)
    have ve0 : v e=0 := by
      by_contra h
      exact Finset.not_mem_erase e S (vs.1 ((mem_weightSupport _ _).mpr h))
    by_cases base : s=0
    · left
      by_contra out
      have h := strict e (Finset.mem_erase.mpr ⟨out,eS⟩)
      rw [coords e,base,zero_mul,add_zero] at ve0
      linarith
    · by_cases top : s=t
      · right
        by_contra out
        have h := bStrict e (Finset.mem_erase.mpr ⟨out,eS⟩)
        rw [coords e,top] at ve0
        exact (ne_of_gt h) ve0
      · exfalso
        have sPos : 0<s := lt_of_le_of_ne s0 (Ne.symm base)
        have stLt : s<t := lt_of_le_of_ne st top
        have ratio : 0<s/t ∧ s/t<1 := ⟨div_pos sPos tp,(div_lt_one tp).mpr stLt⟩
        have mixed : v e=(1-s/t)*a e+(s/t)*b e := by
          rw [coords e]
          change a e+s*r e=(1-s/t)*a e+(s/t)*(a e+t*r e)
          field_simp [ne_of_gt tp]
          ring
        by_cases e0 : e=e₀
        · have h := bStrict e (Finset.mem_erase.mpr ⟨e0.trans_ne ne.symm,eS⟩)
          have z := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ratio.2]) (asup.2 e))
            (mul_pos ratio.1 h)
          linarith
        · have h := strict e (Finset.mem_erase.mpr ⟨e0,eS⟩)
          have z := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ratio.2) h)
            (mul_nonneg ratio.1.le (bp e))
          linarith
  · rintro (rfl | rfl)
    · exact ⟨a,asup,qa⟩
    · exact ⟨b,⟨bSupport,bp⟩,bq⟩

end Papers.RealRadon
