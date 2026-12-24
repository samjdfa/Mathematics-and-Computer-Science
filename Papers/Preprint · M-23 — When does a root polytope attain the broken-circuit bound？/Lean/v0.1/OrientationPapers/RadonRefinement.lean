import OrientationPapers.EmptyTriangulation

namespace Papers.RadonSupport

variable {E : Type} [DecidableEq E]

private theorem evaluation_nonneg (labels : List E) (C : E → Nat → Int) (w : E → Int) (k : Nat)
    (h : ∀ i ∈ labels, 0 ≤ w i*C i k) : 0 ≤ evaluation labels C w k := by
  induction labels with
  | nil => exact le_rfl
  | cons i l ih =>
    exact Int.add_nonneg (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem evaluation_positive (labels : List E) (C : E → Nat → Int) (w : E → Int) (k : Nat)
    (h : ∀ i ∈ labels, 0 ≤ w i*C i k) (witness : ∃ i ∈ labels, 0 < w i*C i k) :
    0 < evaluation labels C w k := by
  induction labels with
  | nil => simp at witness
  | cons i l ih =>
    obtain ⟨j,hj,hp⟩ := witness
    have tail : ∀ a ∈ l, 0 ≤ w a*C a k := fun a ha => h a (List.mem_cons_of_mem _ ha)
    rcases List.mem_cons.mp hj with rfl | ht
    · have lower := evaluation_nonneg l C w k tail
      change 0 < w j*C j k + evaluation l C w k
      omega
    · have hp := ih tail ⟨j,ht,hp⟩
      have hl := h i List.mem_cons_self
      change 0 < w i*C i k + evaluation l C w k
      omega

private theorem evaluation_neg (labels : List E) (C : E → Nat → Int) (w : E → Int) (k : Nat) :
    evaluation labels C (fun i => -w i) k = -evaluation labels C w k := by
  simpa [Int.neg_mul] using scale_evaluation labels C (-1) w k

private theorem scale_supported {s : List E} {w : E → Int} (hw : Supported s w) (t : Int) :
    Supported s (fun i => t*w i) := by
  intro i hi
  simp [hw i hi]

/-- A section refines the cone of an independent set if each of its
points lies in a section face whose entire cone stays in that set. -/
def RefinesIndependent {labels : List E} {C : E → Nat → Int} (T : SectionTriangulation labels C) : Prop :=
  ∀ s, (∀ i ∈ s, i ∈ labels) → Independent labels C s →
    ∀ q, PositiveCone labels C s q → ∃ F, T.face F ∧ PositiveCone labels C F q ∧
      ∀ v, PositiveCone labels C F v → PositiveCone labels C s v

/-- Common refinement of every independent cone forces every
circuit Radon point to be a vertex. The rational coefficient proof
uses the exact intersection ray and the common-face axiom. -/
theorem radon_closed_of_refinement {labels : List E} {C : E → Nat → Int} (nd : labels.Nodup)
    (section : ∀ i ∈ labels, C i 0=1) (T : SectionTriangulation labels C)
    (refines : RefinesIndependent T) : RadonClosed labels C := by
  intro t w inside circ
  obtain ⟨i₀,hi₀⟩ : ∃ i, i ∈ t := by
    cases he : t with
    | nil => exact False.elim (circ.1 he)
    | cons e es => exact ⟨e,by simp⟩
  have nz := circ.2.2.1 i₀ hi₀
  have pos : ∃ i ∈ t, 0 < w i := by
    by_contra hp
    have non (i : E) (hi : i ∈ labels) : 0 ≤ (-w i)*C i 0 := by
      rw [section i hi,Int.mul_one]
      by_cases ht : i ∈ t
      · by_contra bad
        exact hp ⟨i,ht,by omega⟩
      · simp [circ.2.1 i ht]
    have strict : 0 < (-w i₀)*C i₀ 0 := by
      rw [section _ (inside _ hi₀),Int.mul_one]
      by_contra bad
      exact hp ⟨i₀,hi₀,by omega⟩
    have positive := evaluation_positive labels C (fun i => -w i) 0 non ⟨i₀,inside _ hi₀,strict⟩
    rw [evaluation_neg,circ.2.2.2.1] at positive
    omega
  have neg : ∃ j ∈ t, w j<0 := by
    obtain ⟨i,hi,wi⟩ := pos
    by_contra hn
    have non (k : E) (hk : k ∈ labels) : 0 ≤ w k*C k 0 := by
      rw [section k hk,Int.mul_one]
      by_cases ht : k ∈ t
      · by_contra bad
        exact hn ⟨k,ht,by omega⟩
      · simp [circ.2.1 k ht]
    have p := evaluation_positive labels C w 0 non
      ⟨i,inside i hi,by simpa [section i (inside i hi)] using wi⟩
    rw [circ.2.2.2.1] at p
    omega
  obtain ⟨i,hi,wi⟩ := pos
  obtain ⟨j,hj,wj⟩ := neg
  let plus := t.filter fun x => decide (0 < w x)
  let minus := t.filter fun x => decide (w x<0)
  let q := evaluation labels C (positivePart w)
  have qpos : 0 < q 0 := by
    apply evaluation_positive
    · intro k hk
      rw [section k hk,Int.mul_one]
      exact Int.le_max_right _ _
    · exact ⟨i,inside i hi,by simpa [section i (inside i hi),positivePart,max_eq_left wi.le] using wi⟩
  have both : PositiveCone labels C plus q ∧ PositiveCone labels C minus q :=
    (strict_circuit_ray labels C t w circ i hi wi q).mpr ⟨1,1,by omega,by omega,by intro k; simp [q]⟩
  obtain ⟨pInd,mInd⟩ := strict_circuit_sign_sets_independent labels C t w circ i j hi hj wi wj
  obtain ⟨F,hF,⟨a,u,ap,us,un,ue⟩,pSub⟩ := refines plus
    (fun k hk => inside k (List.mem_filter.mp hk).1) pInd q both.1
  obtain ⟨G,hG,⟨b,v,bp,vs,vn,ve⟩,mSub⟩ := refines minus
    (fun k hk => inside k (List.mem_filter.mp hk).1) mInd q both.2
  let U (i : E) := b*u i
  let V (i : E) := a*v i
  have equ (k : Nat) : evaluation labels C U k=evaluation labels C V k := by
    rw [scale_evaluation,scale_evaluation,ue,ve]
    ac_rfl
  have uv : U=V := T.intersection F G hF hG U V
    (scale_supported us b) (scale_supported vs a)
    (fun i => Int.mul_nonneg bp.le (un i)) (fun i => Int.mul_nonneg ap.le (vn i)) equ
  have some (i : E) : (∀ i, U i=0) → False := by
    intro h
    have z : evaluation labels C U 0=0 := by
      simp [evaluation,h]
    rw [scale_evaluation,ue] at z
    have p := Int.mul_pos bp (Int.mul_pos ap qpos)
    omega
  obtain ⟨e,eu⟩ := Classical.not_forall.mp (some i₀)
  have eF : e ∈ F := by by_contra h; exact eu (scale_supported us b e h)
  have eG : e ∈ G := by by_contra h; exact eu (uv.symm ▸ scale_supported vs a e h)
  have el := T.inside F hF e eF
  have single (s : List E) (es : e∈s) : PositiveCone labels C s (C e) := by
    refine ⟨1,delta e 1,by omega,?_,?_,?_⟩
    · intro k hk
      have ne : k≠e := fun h => hk (h ▸ es)
      simp [delta,ne]
    · intro k; unfold delta; split <;> omega
    · intro k; exact evaluation_single labels nd C e el 1 k
  obtain ⟨c,d,cn,dp,relation⟩ := (strict_circuit_ray labels C t w circ i hi wi (C e)).mp
    ⟨pSub _ (single F eF),mSub _ (single G eG)⟩
  have dEq : d=c*q 0 := by simpa [q,section e el] using relation 0
  have cp : 0 < c := by
    by_contra h
    have zero : c=0 := by omega
    simp [zero,Int.ne_of_gt dp] at dEq
  refine ⟨e,el,q 0,qpos,?_⟩
  intro k
  have h := relation k
  change d*C e k=c*q k at h
  rw [dEq,Int.mul_assoc] at h
  have cancel : c*(q 0*C e k-q k)=0 := by rw [Int.mul_sub,h,Int.sub_self]
  have zero := (Int.mul_eq_zero.mp cancel).resolve_left (Int.ne_of_gt cp)
  omega

end Papers.RadonSupport
