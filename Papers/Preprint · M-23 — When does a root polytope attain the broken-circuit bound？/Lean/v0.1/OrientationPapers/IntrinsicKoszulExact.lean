import OrientationPapers.CoordinateKoszulExact

namespace Papers.RealStress

open Papers.RealRadon Papers.ShellingCohomology
open scoped BigOperators

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ
local notation "Actual" => Fin n → ℕ
local notation "Chart" => Fin d → ℕ

structure FaceChart (C : Fin n → Coord) (J : Finset (Fin n)) where
  coordinates : Coord →ₗ[ℝ] Coord
  basis : Fin d → Coord
  active : Finset (Fin d)
  labels : {i : Fin d // i∈active} ≃ {j : Fin n // j∈J}
  reconstruct : ∀ q, (∑ i, coordinates q i • basis i)=q
  delta : ∀ i j, coordinates (basis i) j=if j=i then 1 else 0
  column : ∀ i : {i : Fin d // i∈active}, basis i.val=C (labels i).val

private theorem independent_columns_distinct (C : Fin n → Coord) {J : Finset (Fin n)}
    (h : FaceIndependent C J) {i j : Fin n} (hi : i∈J) (hj : j∈J) (eq : C i=C j) : i=j := by
  by_contra ne
  let a := vertexWeight i-vertexWeight j
  have asup : weightSupport a⊆J := by
    intro e he
    by_contra outside
    have ni : e≠i := fun eq => outside (eq.symm ▸ hi)
    have nj : e≠j := fun eq => outside (eq.symm ▸ hj)
    exact (mem_weightSupport a e).mp he (by simp [a,vertexWeight,ni,nj])
  have dep : combination C a=0 := by
    rw [show a=vertexWeight i-vertexWeight j from rfl,map_sub,vertexWeight_value,
      vertexWeight_value,eq,sub_self]
  have zero := congrFun (h a asup dep) i
  simp [a,vertexWeight,ne] at zero

theorem faceChart_exists (C : Fin n → Coord) (J : Finset (Fin n)) (ind : FaceIndependent C J) :
    Nonempty (FaceChart C J) := by
  classical
  obtain ⟨D,b,A,reconstruct,delta,_,good,back⟩ := real_annihilator_chart C J ind
  have represents (i : {i : Fin d // i∈A}) : ∃ j : {j : Fin n // j∈J}, b i.val=C j.val := by
    obtain ⟨j,hj,eq⟩ := good i.val i.property
    exact ⟨⟨j,hj⟩,eq⟩
  choose L eq using represents
  have bij : Function.Bijective L := by
    constructor
    · intro i j same
      apply Subtype.ext
      by_contra ne
      have value : b i.val=b j.val := (eq i).trans ((congrArg (fun e => C e.val) same).trans (eq j).symm)
      have h := congrArg (fun q => D q i.val) value
      rw [delta,delta,if_pos rfl,if_neg ne] at h
      norm_num at h
    · intro j
      obtain ⟨i,hi,e⟩ := back j.val j.property
      exact ⟨⟨i,hi⟩,Subtype.ext (independent_columns_distinct C ind (L ⟨i,hi⟩).property
        j.property ((eq ⟨i,hi⟩).symm.trans e.symm))⟩
  exact ⟨⟨D,b,A,Equiv.ofBijective L bij,reconstruct,delta,eq⟩⟩

namespace FaceChart

variable {C : Fin n → Coord} {J : Finset (Fin n)} (F : FaceChart C J)

def toChart (a : Actual) : Chart :=
  fun i => if h : i∈F.active then a (F.labels ⟨i,h⟩).val else 0

def toLabels (a : Chart) : Actual :=
  fun j => if h : j∈J then a (F.labels.symm ⟨j,h⟩).val else 0

theorem toChart_support (a : Actual) : exponentSupport F.active (F.toChart a) :=
  fun _ h => dif_neg h

theorem toLabels_support (a : Chart) : exponentSupport J (F.toLabels a) :=
  fun _ h => dif_neg h

@[simp] theorem toChart_at (a : Actual) (i : {i : Fin d // i∈F.active}) :
    F.toChart a i.val=a (F.labels i).val := by simp [toChart,i.property]

@[simp] theorem toLabels_at (a : Chart) (i : {i : Fin d // i∈F.active}) :
    F.toLabels a (F.labels i).val=a i.val := by simp [toLabels,(F.labels i).property]

theorem toLabels_toChart (a : Actual) (h : exponentSupport J a) :
    F.toLabels (F.toChart a)=a := by
  funext j
  by_cases complete : j∈J
  · simp [toLabels,toChart,complete,(F.labels.symm ⟨j,complete⟩).property]
  · simp [toLabels,complete,h j complete]

theorem toChart_toLabels (a : Chart) (h : exponentSupport F.active a) :
    F.toChart (F.toLabels a)=a := by
  funext j
  by_cases complete : j∈F.active
  · simp [toChart,complete]
  · simp [toChart,complete,h j complete]

private theorem sum_labels (f : Fin n → ℝ) :
    (∑ i∈F.active.attach, f (F.labels i).val)=∑ j∈J, f j := by
  apply Finset.sum_bij (fun i _ => (F.labels i).val)
  · exact fun i _ => (F.labels i).property
  · intro i _ j _ eq
    exact F.labels.injective (Subtype.ext eq)
  · intro j hj
    let i := F.labels.symm ⟨j,hj⟩
    exact ⟨i,Finset.mem_attach _,congrArg Subtype.val (F.labels.apply_symm_apply ⟨j,hj⟩)⟩
  · intro i _
    rfl

private theorem degree_on_labels (a : Actual) (h : exponentSupport J a) :
    exponentDegree (F.toChart a)=exponentDegree a := by
  unfold exponentDegree
  rw [← Finset.sum_subset (Finset.subset_univ F.active) (fun i _ => F.toChart_support a i),
    ← Finset.sum_subset (Finset.subset_univ J) (fun j _ => h j),← Finset.sum_attach]
  apply Finset.sum_bij (fun i _ => (F.labels i).val)
  · exact fun i _ => (F.labels i).property
  · intro i _ j _ eq
    exact F.labels.injective (Subtype.ext eq)
  · intro j hj
    let i := F.labels.symm ⟨j,hj⟩
    exact ⟨i,Finset.mem_attach _,congrArg Subtype.val (F.labels.apply_symm_apply ⟨j,hj⟩)⟩
  · intro i _
    exact F.toChart_at a i

private theorem degree_on_chart (a : Chart) (h : exponentSupport F.active a) :
    exponentDegree (F.toLabels a)=exponentDegree a := by
  have e := F.degree_on_labels (F.toLabels a) (F.toLabels_support a)
  rw [F.toChart_toLabels a h] at e
  exact e.symm

private theorem pred_support {k : ℕ} (A : Finset (Fin k)) (a : Fin k → ℕ) (i : Fin k) (hi : i∈A) :
    exponentSupport A (exponentPred a i) ↔ exponentSupport A a := by
  unfold exponentSupport
  constructor <;> intro h j hj
  · have ne : j≠i := fun eq => hj (eq.symm ▸ hi)
    simpa only [exponentPred,if_neg ne] using h j hj
  · have ne : j≠i := fun eq => hj (eq.symm ▸ hi)
    simpa only [exponentPred,if_neg ne] using h j hj

private theorem toLabels_pred (a : Chart) (i : {i : Fin d // i∈F.active}) :
    F.toLabels (exponentPred a i.val)=exponentPred (F.toLabels a) (F.labels i).val := by
  funext j
  by_cases hj : j∈J
  · let b := F.labels.symm ⟨j,hj⟩
    have eb : (F.labels b).val=j := congrArg Subtype.val (F.labels.apply_symm_apply ⟨j,hj⟩)
    have cond : b.val=i.val ↔ j=(F.labels i).val := by
      rw [← eb]
      exact ⟨fun eq => congrArg (fun i : {i : Fin d // i∈F.active} => (F.labels i).val) (Subtype.ext eq),
        fun eq => congrArg Subtype.val (F.labels.injective (Subtype.ext eq))⟩
    simp only [toLabels,dif_pos hj,exponentPred,show (F.labels.symm ⟨j,hj⟩).val=b.val from rfl,cond]
  · have ne : j≠(F.labels i).val := fun e => hj (e.symm ▸ (F.labels i).property)
    simp [toLabels,hj,exponentPred,ne]

noncomputable def encodeFormFamily (f : Actual → List Coord → ℝ) (a : Chart) (w : List (Fin d)) : ℝ :=
  if exponentSupport F.active a then f (F.toLabels a) (w.map F.basis) else 0

noncomputable def decodeFormFamily (g : Chart → List (Fin d) → ℝ) (a : Actual) (w : List Coord) : ℝ :=
  if exponentSupport J a then expandForm F.coordinates (g (F.toChart a)) w else 0

theorem encodeFormFamily_homogeneous {r s : ℕ} (f : koszulSpace (V := Coord) J r s) :
    CoordinateHomogeneous F.active r s (F.encodeFormFamily f.val) := by
  classical
  refine ⟨?_ ,?_⟩
  · intro a
    by_cases h : exponentSupport F.active a
    · have form := f.property.1 (F.toLabels a)
      refine ⟨?_ ,?_⟩
      · intro p x y q
        simpa [encodeFormFamily,h,List.map_append] using form.1 (p.map F.basis) (F.basis x) (F.basis y)
          (q.map F.basis)
      · intro w absent
        have len : w.length≠r := absent.resolve_right (by simp)
        simpa [encodeFormFamily,h] using form.2.1 (w.map F.basis) (by simpa using len)
    · constructor <;> simp [encodeFormFamily,h,Alternates]
  · intro a invalid
    funext w
    by_cases support : exponentSupport F.active a
    · rw [encodeFormFamily,if_pos support]
      have bad : ¬(exponentDegree (F.toLabels a)=s ∧ exponentSupport J (F.toLabels a)) :=
        fun h => invalid ⟨(F.degree_on_chart a support).symm.trans h.1,support⟩
      rw [f.property.2 _ bad]
      rfl
    · simp [encodeFormFamily,support]

theorem decodeFormFamily_homogeneous {r s : ℕ} {g : Chart → List (Fin d) → ℝ}
    (h : CoordinateHomogeneous F.active r s g) :
    F.decodeFormFamily g∈koszulSpace (V := Coord) J r s := by
  classical
  refine ⟨?_ ,?_⟩
  · intro a
    by_cases support : exponentSupport J a
    · simpa [decodeFormFamily,support] using expandForm_isForm F.coordinates (h.1 (F.toChart a))
    · simpa [decodeFormFamily,support] using (realFormSpace Coord r).zero_mem
  · intro a invalid
    funext w
    by_cases support : exponentSupport J a
    · have no : ¬(exponentDegree (F.toChart a)=s ∧ exponentSupport F.active (F.toChart a)) := by
        intro good
        exact invalid ⟨(F.degree_on_labels a support).symm.trans good.1,support⟩
      simp [decodeFormFamily,support,h.2 _ no,expandForm_zero]
    · simp [decodeFormFamily,support]

/-- The intrinsic face resolution becomes the coordinate Koszul
differential after evaluation on the adapted chart vectors. -/
theorem encodeKoszul (f : Actual → List Coord → ℝ) :
    F.encodeFormFamily (koszulOn C J f)=coordinateDifferential F.active (F.encodeFormFamily f) := by
  classical
  funext a w
  by_cases support : exponentSupport F.active a
  · rw [encodeFormFamily,if_pos support,koszulOn,coordinateDifferential]
    rw [← Finset.sum_labels F,← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i _
    rw [F.toLabels_at a i]
    by_cases pos : 0<a i.val
    · rw [if_pos pos,if_pos pos,encodeFormFamily,
        if_pos ((pred_support F.active a i.val i.property).mpr support),
        F.toLabels_pred a i,List.map_cons,F.column]
    · simp [pos]
  · rw [encodeFormFamily,if_neg support,coordinateDifferential]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have bad := mt (pred_support F.active a i hi).mp support
    simp [encodeFormFamily,bad]

theorem encode_decode_at {g : Chart → List (Fin d) → ℝ} {r s : ℕ}
    (h : CoordinateHomogeneous F.active r s g) :
    F.encodeFormFamily (F.decodeFormFamily g)=g := by
  classical
  funext a w
  by_cases valid : exponentSupport F.active a
  · rw [encodeFormFamily,if_pos valid,decodeFormFamily,if_pos (F.toLabels_support a),
      F.toChart_toLabels a valid,expandForm_basis F.coordinates F.basis F.delta]
  · rw [encodeFormFamily,if_neg valid,h.2 a (fun e => valid e.2)]
    rfl

theorem encode_injective {r s : ℕ} {f g : koszulSpace (V := Coord) J r s}
    (eq : F.encodeFormFamily f.val=F.encodeFormFamily g.val) : f=g := by
  classical
  apply Subtype.ext
  funext a w
  by_cases good : exponentSupport J a
  · have each (u : List (Fin d)) : f.val a (u.map F.basis)=g.val a (u.map F.basis) := by
      have e := congrFun (congrFun eq (F.toChart a)) u
      simpa only [encodeFormFamily,if_pos (F.toChart_support a),F.toLabels_toChart a good] using e
    rw [← form_expanded F.coordinates F.basis F.reconstruct (f.property.1 a) w,
      ← form_expanded F.coordinates F.basis F.reconstruct (g.property.1 a) w,funext each]
  · rw [f.property.2 a (fun h => good h.2),g.property.2 a (fun h => good h.2)]

end FaceChart

/-- Exactness of the actual local resolution at every intermediate
positive symmetric degree of an arbitrary independent face. The preimage
is transported from the positive-multidegree coordinate contraction. -/
theorem real_local_koszul_exact (C : Fin n → Coord) (J : Finset (Fin n))
    (ind : FaceIndependent C J) (r s : ℕ)
    (f : koszulSpace (V := Coord) J (r+1) (s+1)) (cycle : koszulMap C J r (s+1) f=0) :
    ∃ g : koszulSpace (V := Coord) J (r+2) s, koszulMap C J (r+1) s g=f := by
  obtain ⟨F⟩ := faceChart_exists C J ind
  have homogeneous := F.encodeFormFamily_homogeneous f
  have closed : coordinateDifferential F.active (F.encodeFormFamily f.val)=0 := by
    rw [← F.encodeKoszul]
    have e := congrArg Subtype.val cycle
    change koszulOn C J f.val=0 at e
    rw [e]
    funext a w
    simp [FaceChart.encodeFormFamily]
  obtain ⟨g,h,e⟩ := coordinate_positive_exact F.active (r+1) s _ homogeneous closed
  let v : koszulSpace (V := Coord) J (r+2) s :=
    ⟨F.decodeFormFamily g,F.decodeFormFamily_homogeneous h⟩
  refine ⟨v,F.encode_injective ?_⟩
  change F.encodeFormFamily (koszulOn C J (F.decodeFormFamily g))=F.encodeFormFamily f.val
  rwa [F.encodeKoszul,F.encode_decode_at h]

theorem real_local_koszul_terminal (C : Fin n → Coord) (J : Finset (Fin n))
    (ind : FaceIndependent C J) (s : ℕ) :
    Function.Surjective (koszulMap C J 0 s) := by
  obtain ⟨F⟩ := faceChart_exists C J ind
  intro f
  obtain ⟨g,h,e⟩ := coordinate_terminal_surjective F.active s _ (F.encodeFormFamily_homogeneous f)
  let v : koszulSpace (V := Coord) J 1 s :=
    ⟨F.decodeFormFamily g,F.decodeFormFamily_homogeneous h⟩
  refine ⟨v,F.encode_injective ?_⟩
  change F.encodeFormFamily (koszulOn C J (F.decodeFormFamily g))=F.encodeFormFamily f.val
  rwa [F.encodeKoszul,F.encode_decode_at h]

end Papers.RealStress
