import OrientationPapers.StressResolution
import OrientationPapers.StressRankComparison

namespace Papers.RealStress

open Papers.RealRadon Papers.ShellingCohomology Papers.StressChase
  Papers.EhrhartCoefficients
open scoped BigOperators

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ

variable (C : Fin n → Coord) (X Y : Finset (Fin n) → Prop)

noncomputable def stressSpace (i j : ℕ) : Submodule ℝ (globalTerm (d := d) X Y j i 0) :=
  match i with
  | 0 => ⊤
  | k+1 => (globalVertical X Y C j k 0).ker

noncomputable def stressBoundary (i j : ℕ) :
    stressSpace C X Y i (j+1) →ₗ[ℝ] stressSpace C X Y i j where
  toFun f := ⟨globalBoundary X Y j i 0 f.val,by
    cases i with
    | zero => exact Submodule.mem_top
    | succ i =>
      have e : globalVertical X Y C (j+1) i 0 f.val=0 := f.property
      change globalVertical X Y C j i 0 (globalBoundary X Y j (i+1) 0 f.val)=0
      rw [global_vertical_horizontal_comm,e,map_zero]⟩
  map_add' := by intro f g; exact Subtype.ext (map_add _ f.val g.val)
  map_smul' := by intro c f; exact Subtype.ext (map_smul _ c f.val)

noncomputable def localAnnConstant (J : Finset (Fin n)) (i : ℕ) :
    columnAnnForms C J i →ₗ[ℝ] koszulSpace (V := Coord) J i 0 :=
  (formAsConstant J i).comp
    { toFun := fun f => ⟨f.val,f.property.1⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

private theorem localAnnConstant_inj (J : Finset (Fin n)) (i : ℕ) :
    Function.Injective (localAnnConstant C J i) := by
  intro f g eq
  exact Subtype.ext (congrArg Subtype.val ((formAsConstant_bijective J i).1 eq))

theorem localAnnConstant_range (J : Finset (Fin n)) (i : ℕ) (v : koszulSpace (V := Coord) J i 0) :
    (∃ a, localAnnConstant C J i a=v) ↔
      match i with | 0 => True | k+1 => koszulMap C J k 0 v=0 := by
  obtain ⟨f,rfl⟩ := (formAsConstant_bijective J i).2 v
  cases i with
  | zero =>
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    have ann : ∀ e∈J, ∀ p q, f.val (p++C e::q)=0 := fun _ _ p q =>
      f.property.2.1 _ (by simp)
    exact ⟨⟨f.val,f.property,ann⟩,rfl⟩
  | succ i =>
    rw [constant_koszul_kernel]
    constructor
    · rintro ⟨a,eq⟩
      have ef := (formAsConstant_bijective J (i+1)).1 eq
      exact (congrArg Subtype.val ef) ▸ a.property.2
    · intro ann
      exact ⟨⟨f.val,f.property,ann⟩,rfl⟩

local notation "Faces" j => ExteriorFace (relativeFaces X Y) j

/-- The stress coefficient space is precisely the product of the
exterior annihilator spaces over the retained faces. -/
noncomputable def stressFaceEquiv (i j : ℕ) :
    (∀ F : Faces j, columnAnnForms C F.val i) ≃ₗ[ℝ] stressSpace C X Y i j := by
  classical
  let K := globalFaceEquiv (d := d) X Y j i 0
  let include (f : ∀ F : Faces j, columnAnnForms C F.val i) :=
    K.symm (fun F => localAnnConstant C F.val i (f F))
  have inSpace (f : ∀ F : Faces j, columnAnnForms C F.val i) : include f∈stressSpace C X Y i j := by
    cases i with
    | zero => exact Submodule.mem_top
    | succ i =>
      change globalVertical X Y C j i 0 (include f)=0
      apply (globalFaceEquiv X Y j i 1).injective
      funext F
      rw [globalVertical_at_face,map_zero]
      rw [show globalFaceEquiv X Y j (i+1) 0 (include f)=
        (fun F => localAnnConstant C F.val (i+1) (f F)) from K.apply_symm_apply _]
      exact (localAnnConstant_range C F.val (i+1) _).mp ⟨f F,rfl⟩
  refine LinearEquiv.ofBijective
    { toFun := fun f => ⟨include f,inSpace f⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        unfold include
        rw [← map_add]
        congr 1
        funext F
        exact map_add _ _ _
      map_smul' := by
        intro c f
        apply Subtype.ext
        unfold include
        rw [← map_smul]
        congr 1
        funext F
        exact map_smul _ _ _ } ?_
  constructor
  · intro f g eq
    have e := K.symm.injective (congrArg Subtype.val eq)
    funext F
    exact localAnnConstant_inj C F.val i (congrFun e F)
  · intro v
    have existsLocal (F : Faces j) : ∃ a, localAnnConstant C F.val i a=K v.val F := by
      apply (localAnnConstant_range C F.val i _).mpr
      cases i with
      | zero => trivial
      | succ i =>
        have z : globalVertical X Y C j i 0 v.val=0 := v.property
        exact (globalVertical_at_face X Y C j i 0 v.val F).symm.trans
          (by rw [z,map_zero]; rfl)
    choose f ef using existsLocal
    exact ⟨f,Subtype.ext (by
      change include f=v.val
      apply K.injective
      rw [include,K.apply_symm_apply]
      exact funext ef)⟩

theorem columnAnnForms_finite (J : Finset (Fin n)) (ind : FaceIndependent C J) (i : ℕ) :
    FiniteDimensional ℝ (columnAnnForms C J i) := by
  obtain ⟨D,b,A,basis,delta,_,there,back⟩ := real_annihilator_chart C J ind
  have eq : columnAnnForms C J i=annFormSpace b A i := by
    ext f
    change (IsRealForm i f ∧ (∀ j∈J, ∀ p q, f (p++C j::q)=0)) ↔
      (IsRealForm i f ∧ (∀ j∈A, ∀ p q, f (p++b j::q)=0))
    constructor
    · rintro ⟨form,vanishes⟩
      refine ⟨form,?_⟩
      intro j hj p q
      obtain ⟨k,hk,e⟩ := there j hj
      rw [e,vanishes k hk p q]
    · rintro ⟨form,vanishes⟩
      refine ⟨form,?_⟩
      intro j hj p q
      obtain ⟨k,hk,e⟩ := back j hj
      rw [e,vanishes k hk p q]
  rw [eq]
  let Z : Finset (Fin d) → Prop := fun G => Disjoint G A
  letI := finiteFaces Z i
  let E := (annFormCoordinates D b basis delta A i).trans (exteriorWordEquiv (K := ℝ) Z i)
  exact FiniteDimensional.of_injective E.toLinearMap E.injective

theorem stressSpace_finite (ind : ∀ F, X F → FaceIndependent C F) (i j : ℕ) :
    FiniteDimensional ℝ (stressSpace C X Y i j) := by
  letI := finiteFaces (relativeFaces X Y) j
  letI (F : Faces j) := columnAnnForms_finite C F.val (ind F.val F.property.2.1) i
  exact FiniteDimensional.of_injective (stressFaceEquiv C X Y i j).symm.toLinearMap
    (stressFaceEquiv C X Y i j).symm.injective

theorem stressSpace_finrank (ind : ∀ F, X F → FaceIndependent C F) (i j : ℕ) :
    Module.finrank ℝ (stressSpace C X Y i j)=
      @Fintype.card _ (finiteFaces (relativeFaces X Y) j)*(d-j).choose i := by
  classical
  letI := finiteFaces (relativeFaces X Y) j
  letI (F : Faces j) := columnAnnForms_finite C F.val (ind F.val F.property.2.1) i
  rw [← (stressFaceEquiv C X Y i j).finrank_eq,Module.finrank_pi]
  have e (F : Faces j) : Module.finrank ℝ (columnAnnForms C F.val i)=(d-j).choose i := by
    rw [columnAnnForms_dimension C F.val (ind F.val F.property.2.1),F.property.1]
  simp [e,nsmul_eq_mul]

theorem stressBoundary_exact (xDown : DownClosed X) (yDown : DownClosed Y)
    (abs : LinksExactBelow (K := ℝ) X d)
    (boundary : LinksExactBelow (K := ℝ) (boundaryWithin X Y) (d-1)) (ind : ∀ F, X F → FaceIndependent C F)
    (i j : ℕ) (belowTop : j+i<d) (v : stressSpace C X Y i j)
    (cycle : match j with | 0 => True | k+1 => stressBoundary C X Y i k v=0) :
    ∃ w, stressBoundary C X Y i j w=v := by
  cases i with
  | zero =>
    have subCycle : match j with
        | 0 => True
        | k+1 => globalBoundary X Y k 0 0 v.val=0 := by
      cases j with
      | zero => trivial
      | succ j => exact congrArg Subtype.val cycle
    obtain ⟨w,e⟩ := globalTerm_exact_below X Y xDown yDown abs boundary j 0 0 (by omega) v.val subCycle
    exact ⟨⟨w,Submodule.mem_top⟩,Subtype.ext e⟩
  | succ i =>
    have exact := stress_chains_exact_below X Y xDown yDown C abs boundary ind (i+1) j belowTop
    cases j
    · exact exact v
    · exact exact v cycle

theorem stressBoundary_squared (xDown : DownClosed X) (yDown : DownClosed Y)
    (i j : ℕ) (v : stressSpace C X Y i (j+2)) :
    stressBoundary C X Y i j (stressBoundary C X Y i (j+1) v)=0 :=
  Subtype.ext (globalBoundary_squared X Y xDown yDown j i 0 v.val)

def actualFaceList : List (List (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter X).toList.map faceWord

noncomputable def actualBoundaryFlag (F : List (Fin n)) : Bool := by
  classical
  exact decide (Y F.toFinset)

private theorem actualFaceList_rank (i j : ℕ) :
    faceDegreeRank (actualFaceList X) (actualBoundaryFlag Y) d i j=
      @Fintype.card _ (finiteFaces (relativeFaces X Y) j)*(d-j).choose i := by
  classical
  let Z := relativeFaces X Y
  let faces : Finset (Finset (Fin n)) := (Finset.univ.powersetCard j).filter Z
  have e (F : Finset (Fin n)) :
      (decide ((faceWord F).length=j) && !(actualBoundaryFlag Y (faceWord F)))=true ↔
        F.card=j ∧ ¬Y F := by
    simp [actualBoundaryFlag,faceWord_length,faceWord_set]
  have k : ((((Finset.univ : Finset (Finset (Fin n))).filter X).toList.map faceWord).filter
      (fun F => decide (F.length=j) && !(actualBoundaryFlag Y F))).length=faces.card := by
    rw [List.filter_map,List.length_map]
    have same :
        (((Finset.univ : Finset (Finset (Fin n))).filter X).toList.filter
          (fun F => decide ((faceWord F).length=j) && !(actualBoundaryFlag Y (faceWord F)))).toFinset=faces := by
      ext F
      simp only [List.mem_toFinset,List.mem_filter,Finset.mem_toList,Finset.mem_filter,
        Finset.mem_univ,true_and,Finset.mem_powersetCard,Finset.subset_univ,faces,Z,relativeFaces,e]
      tauto
    calc
      _ = ((((Finset.univ : Finset (Finset (Fin n))).filter X).toList.filter
          (fun F => decide ((faceWord F).length=j) && !(actualBoundaryFlag Y (faceWord F)))).toFinset).card :=
        (List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)).symm
      _ = faces.card := congrArg Finset.card same
  unfold faceDegreeRank actualFaceList
  rw [k]
  exact congrArg (·*(d-j).choose i) (Fintype.card_ofFinset faces (by intro F; simp [faces])).symm

/-- The exact Euler coefficient in the manuscript equals the dimension
of the kernel in degree d-i for the actual exterior-valued complex. -/
theorem actual_stress_kernel_coefficient (xDown : DownClosed X) (yDown : DownClosed Y)
    (abs : LinksExactBelow (K := ℝ) X d)
    (boundary : LinksExactBelow (K := ℝ) (boundaryWithin X Y) (d-1)) (ind : ∀ F, X F → FaceIndependent C F)
    (i : ℕ) (small : i≤d) :
    coefficients d (actualFaceList X) (actualBoundaryFlag Y) i =
      (cycleRank (fun j => stressSpace C X Y i j) (stressBoundary C X Y i) (d-i) : ℤ) := by
  classical
  letI (j : ℕ) := stressSpace_finite C X Y ind i j
  let D := stressBoundary C X Y i
  have exactBelow (j : ℕ) (lt : j<d-i) :
      match j with | 0 => (D 0).range=⊤ | k+1 => (D (k+1)).range=(D k).ker := by
    have row := stressBoundary_exact C X Y xDown yDown abs boundary ind i j (by omega)
    cases j with
    | zero =>
      ext v
      exact ⟨fun _ => Submodule.mem_top,fun _ => row v trivial⟩
    | succ j =>
      ext v
      constructor
      · rintro ⟨w,rfl⟩
        exact stressBoundary_squared C X Y xDown yDown i j w
      · exact row v
  have compare := finite_chain_euler_kernel (fun j => stressSpace C X Y i j) D (d-i) exactBelow
  have sizes (F : List (Fin n)) (mem : F∈actualFaceList X) : F.length≤d := by
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp mem
    have face : X S := (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2
    rw [faceWord_length,← real_span_rank_eq C S (ind S face)]
    have h := Submodule.finrank_mono (show realSpanSpace C S≤⊤ from le_top)
    simpa [Submodule.finrank_top,Module.finrank_fintype_fun_eq_card] using h
  have euler := euler_faces_coefficient d i small (actualFaceList X) (actualBoundaryFlag Y) sizes
  have h (j : ℕ) :
      Module.finrank ℝ (stressSpace C X Y i j)=faceDegreeRank (actualFaceList X) (actualBoundaryFlag Y) d i j :=
    (stressSpace_finrank C X Y ind i j).trans (actualFaceList_rank X Y i j).symm
  simpa only [D,h,euler] using compare

end Papers.RealStress
