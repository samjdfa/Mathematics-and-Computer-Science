import OrientationPapers.RealRadonRay

namespace Papers.RealRadon

open scoped BigOperators

variable {E V : Type} [Fintype E] [DecidableEq E]
  [AddCommGroup V] [Module ℝ V] {C : E → V}

def ContainsAll {L : Finset E} (T : RealTriangulation C L) : Prop :=
  ∀ i∈L, T.face {i}

def CoversCone {L : Finset E} (T : RealTriangulation C L) (S : Finset E) : Prop :=
  ∀ q, InCone C S q → ∃ F, T.face F ∧ InCone C F q ∧ ∀ y, InCone C F y → InCone C S y

theorem CoversCone.trans {L M S : Finset E} {T : RealTriangulation C L} {U : RealTriangulation C M}
    (cover : CoversCone T S) (next : ∀ F, T.face F → CoversCone U F) : CoversCone U S := by
  intro q h
  obtain ⟨F,hF,qF,sub⟩ := cover q h
  obtain ⟨G,hG,qG,inc⟩ := next F hF q qF
  exact ⟨G,hG,qG,fun y hy => sub y (inc y hy)⟩

def removeWeight (p : E) (v : E → ℝ) : E → ℝ :=
  v-v p • vertexWeight p

theorem removeWeight_apply (p : E) (v : E → ℝ) (i : E) :
    removeWeight p v i=if i=p then 0 else v i := by
  by_cases h : i=p <;> simp [removeWeight,vertexWeight,Pi.sub_apply,Pi.smul_apply,h]

theorem removed_combination (p : E) (v : E → ℝ) :
    combination C v=v p • C p+combination C (removeWeight p v) := by
  rw [removeWeight,map_sub,map_smul,vertexWeight_value]
  abel

theorem nonnegative_remove (p : E) (v : E → ℝ) (S : Finset E) (vn : NonnegativeOn S v)
    (B : Finset E) (include : S.erase p⊆B) :
    NonnegativeOn B (removeWeight p v) := by
  refine ⟨?_ ,?_⟩
  · intro j hj
    have nz := (mem_weightSupport _ _).mp hj
    rw [removeWeight_apply] at nz
    have ne : j≠p := fun h => nz (if_pos h)
    have support := vn.1 ((mem_weightSupport _ _).mpr (by simpa [ne] using nz))
    exact include (Finset.mem_erase.mpr ⟨ne,support⟩)
  · intro j
    rw [removeWeight_apply]
    split
    · exact le_rfl
    · exact vn.2 j

def StellarPiece {L : Finset E} (T : RealTriangulation C L) (p : E) (w : E → ℝ)
    (F : Finset E) : Prop :=
  ∃ S, T.face S ∧ F.erase p⊆S ∧ (p∈F → weightSupport w⊆S) ∧
    ∃ j∈weightSupport w, j∉F

private def stellarLift (p : E) (w v : E → ℝ) : E → ℝ :=
  removeWeight p v+v p • w

private theorem stellarLift_combination (p : E) (w v : E → ℝ) (center : combination C w=C p) :
    combination C (stellarLift p w v)=combination C v := by
  rw [stellarLift,map_add,map_smul,center,removed_combination p v,add_comm]

private theorem stellarLift_nonnegative (p : E) (w v : E → ℝ) {F S : Finset E}
    (vw : NonnegativeOn F v) (nonnegative : ∀ j, 0≤w j)
    (edge : F.erase p⊆S) (center : p∈F → weightSupport w⊆S) :
    NonnegativeOn S (stellarLift p w v) := by
  have left := nonnegative_remove p v F vw S edge
  refine ⟨?_ ,fun j => add_nonneg (left.2 j) (mul_nonneg (vw.2 p) (nonnegative j))⟩
  intro j hj
  by_contra no
  have r0 : removeWeight p v j=0 := by
    by_contra h
    exact no (left.1 ((mem_weightSupport _ _).mpr h))
  have product : v p*w j=0 := by
    by_cases hp : p∈F
    · have z : w j=0 := by
        by_contra h
        exact no (center hp ((mem_weightSupport _ _).mpr h))
      simp [z]
    · have z : v p=0 := by
        by_contra h
        exact hp (vw.1 ((mem_weightSupport _ _).mpr h))
      simp [z]
  exact (mem_weightSupport _ _).mp hj (by simp [stellarLift,Pi.add_apply,Pi.smul_apply,r0,product])

private theorem omitted_positive {w : E → ℝ} (wn : ∀ e, 0≤w e) {e : E}
    (mem : e∈weightSupport w) : 0<w e :=
  lt_of_le_of_ne (wn e) (Ne.symm ((mem_weightSupport _ _).mp mem))

private theorem stellar_subdivide_face {L : Finset E} (T : RealTriangulation C L)
    (p : E) (fresh : p∉L) (w : E → ℝ) (wL : NonnegativeOn L w)
    (wpos : (weightSupport w).Nonempty) (center : combination C w=C p)
    (S : Finset E) (hS : T.face S) (inside : weightSupport w⊆S) (q : V) (hq : InCone C S q) :
    ∃ F, StellarPiece T p w F ∧ InCone C F q ∧ ∀ y, InCone C F y → InCone C S y := by
  classical
  let A := weightSupport w
  obtain ⟨a,asup,ae⟩ := hq
  obtain ⟨i,im,least⟩ := least_list A.toList (fun j => a j/w j) (by
    obtain ⟨e,he⟩ := wpos
    have h := Finset.mem_toList.mpr he
    intro empty
    simp [empty] at h)
  have iA := Finset.mem_toList.mp im
  have iS := inside iA
  have pS : p∉S := fun hp => fresh (T.inside S hS hp)
  have wi := omitted_positive wL.2 iA
  let t := a i/w i
  have tp : 0≤t := div_nonneg (asup.2 i) wi.le
  let r := a-t • w
  have nonnegative (j : E) : 0≤r j := by
    by_cases h : j∈A
    · have low := (le_div_iff₀ (omitted_positive wL.2 h)).mp (least j (Finset.mem_toList.mpr h))
      change 0≤a j-t*w j
      exact sub_nonneg.mpr low
    · have z := not_not.mp (by simpa [A,mem_weightSupport] using h)
      simpa [r,Pi.sub_apply,Pi.smul_apply,z] using asup.2 j
  have ri : r i=0 := by change a i-(a i/w i)*w i=0; rw [div_mul_cancel₀ _ (ne_of_gt wi),sub_self]
  have rS : weightSupport r⊆S.erase i := by
    intro j hj
    have nz := (mem_weightSupport _ _).mp hj
    refine Finset.mem_erase.mpr ⟨fun e => nz (e.symm ▸ ri),?_⟩
    by_contra no
    have az : a j=0 := by by_contra h; exact no (asup.1 ((mem_weightSupport _ _).mpr h))
    have wz : w j=0 := by by_contra h; exact no (inside ((mem_weightSupport _ _).mpr h))
    exact nz (by simp [r,Pi.sub_apply,Pi.smul_apply,az,wz])
  let F := insert p (S.erase i)
  let v := r+t • vertexWeight p
  have vs : NonnegativeOn F v := by
    refine ⟨?_ ,fun j => add_nonneg (nonnegative j) (mul_nonneg tp ((vertexWeight_nonneg p).2 j))⟩
    intro j hj
    by_contra no
    have jS : j∉S.erase i := fun h => no (Finset.mem_insert_of_mem h)
    have rz : r j=0 := by by_contra h; exact jS (rS ((mem_weightSupport _ _).mpr h))
    have jp : j≠p := fun h => no (h.symm ▸ Finset.mem_insert_self _ _)
    exact (mem_weightSupport _ _).mp hj (by simp [v,Pi.add_apply,Pi.smul_apply,rz,vertexWeight,jp])
  have ve : combination C v=q := by
    rw [v,r,map_add,map_sub,map_smul,map_smul,center,vertexWeight_value,ae]
    abel
  have edge : F.erase p⊆S := by
    intro j hj
    obtain ⟨jp,hin⟩ := Finset.mem_erase.mp hj
    exact (Finset.mem_erase.mp ((Finset.mem_insert.mp hin).resolve_left jp)).2
  have missing : i∉F := by
    intro h
    rcases Finset.mem_insert.mp h with eq | hin
    · exact pS (eq ▸ iS)
    · exact Finset.not_mem_erase _ _ hin
  refine ⟨F,⟨S,hS,edge,fun _ => inside,i,iA,missing⟩,⟨v,vs,ve⟩,?_⟩
  rintro y ⟨z,zpos,ze⟩
  exact ⟨stellarLift p w z,stellarLift_nonnegative p w z zpos wL.2 edge (fun _ => inside),
    (stellarLift_combination p w z center).trans ze⟩

/-- Stellar insertion at an arbitrary real point of the old
section. The one true center lifts every new face back into
an old simplex. -/
noncomputable def realStellarSection {L : Finset E} (T : RealTriangulation C L)
    (p : E) (fresh : p∉L) (w : E → ℝ) (wL : NonnegativeOn L w)
    (wpos : (weightSupport w).Nonempty) (center : combination C w=C p) :
    RealTriangulation C (insert p L) where
  face := StellarPiece T p w
  inside := by
    rintro F ⟨S,hS,h,_,_⟩ j hj
    by_cases eq : j=p
    · exact Finset.mem_insert.mpr (.inl eq)
    · exact Finset.mem_insert_of_mem (T.inside S hS (h (Finset.mem_erase.mpr ⟨eq,hj⟩)))
  downward := by
    rintro F G ⟨S,hS,edge,active,j,jw,jG⟩ sub
    refine ⟨S,hS,?_ ,fun hp => active (sub hp),j,jw,fun h => jG (sub h)⟩
    intro i hi
    exact edge (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,sub (Finset.mem_erase.mp hi).2⟩)
  independent := by
    rintro F ⟨S,hS,edge,active,j,jw,jF⟩ v vs zero
    have support : weightSupport (stellarLift p w v)⊆S := by
      intro i hi
      by_contra no
      have rem : removeWeight p v i=0 := by
        by_cases eq : i=p
        · simp [removeWeight_apply,eq]
        · have vz : v i=0 := by
            by_contra h
            exact no (edge (Finset.mem_erase.mpr ⟨eq,vs ((mem_weightSupport _ _).mpr h)⟩))
          simp [removeWeight_apply,eq,vz]
      have mul : v p*w i=0 := by
        by_cases fp : p∈F
        · have wi : w i=0 := by
            by_contra h
            exact no (active fp ((mem_weightSupport _ _).mpr h))
          rw [wi,mul_zero]
        · have vp : v p=0 := by
            by_contra h
            exact fp (vs ((mem_weightSupport _ _).mpr h))
          rw [vp,zero_mul]
      exact (mem_weightSupport _ _).mp hi (by simp [stellarLift,Pi.add_apply,Pi.smul_apply,rem,mul])
    have eq := T.independent S hS (stellarLift p w v) support
      ((stellarLift_combination p w v center).trans zero)
    have jp : j≠p := fun e => fresh (e ▸ wL.1 jw)
    have vj : v j=0 := by by_contra h; exact jF (vs ((mem_weightSupport _ _).mpr h))
    have hv := congrFun eq j
    change removeWeight p v j+v p*w j=0 at hv
    rw [removeWeight_apply,if_neg jp,vj,zero_add] at hv
    have vp := (mul_eq_zero.mp hv).resolve_right ((mem_weightSupport _ _).mp jw)
    funext i
    have q := congrFun eq i
    change removeWeight p v i+v p*w i=0 at q
    by_cases ip : i=p
    · simpa [ip] using vp
    · simpa [removeWeight_apply,ip,vp] using q
  intersection := by
    rintro F G ⟨S,hS,es,vs,j,jw,jF⟩ ⟨R,hR,er,vr,i,iw,iG⟩ a b af bf eq
    have lift := T.intersection S R hS hR (stellarLift p w a) (stellarLift p w b)
      (stellarLift_nonnegative p w a af wL.2 es vs) (stellarLift_nonnegative p w b bf wL.2 er vr)
      ((stellarLift_combination p w a center).trans (eq.trans (stellarLift_combination p w b center).symm))
    have apex : a p=b p := by
      apply le_antisymm
      · have ip : i≠p := fun e => fresh (e ▸ wL.1 iw)
        have bi : b i=0 := by by_contra h; exact iG (bf.1 ((mem_weightSupport _ _).mpr h))
        have h := congrFun lift i
        change removeWeight p a i+a p*w i=removeWeight p b i+b p*w i at h
        rw [removeWeight_apply,removeWeight_apply,if_neg ip,if_neg ip,bi,zero_add] at h
        have non : 0≤a i := af.2 i
        exact le_of_mul_le_mul_right (by linarith) (omitted_positive wL.2 iw)
      · have jp : j≠p := fun e => fresh (e ▸ wL.1 jw)
        have aj : a j=0 := by by_contra h; exact jF (af.1 ((mem_weightSupport _ _).mpr h))
        have h := congrFun lift j
        change removeWeight p a j+a p*w j=removeWeight p b j+b p*w j at h
        rw [removeWeight_apply,removeWeight_apply,if_neg jp,if_neg jp,aj,zero_add] at h
        have non : 0≤b j := bf.2 j
        exact le_of_mul_le_mul_right (by linarith) (omitted_positive wL.2 jw)
    funext i
    by_cases e : i=p
    · simpa [e] using apex
    · have h := congrFun lift i
      simpa [stellarLift,removeWeight_apply,e,apex,Pi.add_apply,Pi.smul_apply] using h
  covers := by
    rintro q ⟨v,vpos,eq⟩
    have lift := stellarLift_nonnegative p w v vpos wL.2
      (by intro j hj; exact (Finset.mem_insert.mp (Finset.mem_erase.mp hj).2).resolve_left (Finset.mem_erase.mp hj).1)
      (fun _ => wL.1)
    obtain ⟨S,hS,qS⟩ := T.covers q ⟨stellarLift p w v,lift,(stellarLift_combination p w v center).trans eq⟩
    by_cases inside : weightSupport w⊆S
    · obtain ⟨F,hF,hq,_⟩ := stellar_subdivide_face T p fresh w wL wpos center S hS inside q qS
      exact ⟨F,hF,hq⟩
    · obtain ⟨j,hj,missing⟩ : ∃ j∈weightSupport w, j∉S := by
        by_contra! h
        exact inside h
      exact ⟨S,⟨S,hS,Finset.erase_subset _ _,fun hp => (fresh (T.inside S hS hp)).elim,j,hj,missing⟩,qS⟩

theorem realStellar_covers_old {L : Finset E} (T : RealTriangulation C L)
    (p : E) (fresh : p∉L) (w : E → ℝ) (wL : NonnegativeOn L w)
    (wpos : (weightSupport w).Nonempty) (center : combination C w=C p) :
    ∀ S, T.face S → CoversCone (realStellarSection T p fresh w wL wpos center) S := by
  intro S hS q hq
  by_cases inside : weightSupport w⊆S
  · exact stellar_subdivide_face T p fresh w wL wpos center S hS inside q hq
  · obtain ⟨j,hj,missing⟩ : ∃ j∈weightSupport w, j∉S := by
      by_contra! h
      exact inside h
    exact ⟨S,⟨S,hS,Finset.erase_subset _ _,fun hp => (fresh (T.inside S hS hp)).elim,j,hj,missing⟩,
      hq,fun _ h => h⟩

end Papers.RealRadon
