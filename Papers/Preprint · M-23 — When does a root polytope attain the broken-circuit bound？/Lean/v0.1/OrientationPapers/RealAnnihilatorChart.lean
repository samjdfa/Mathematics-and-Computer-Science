import OrientationPapers.RealTopEquality
import OrientationPapers.RealFormCoordinates

namespace Papers.RealStress

open Papers.RealRadon Papers.ShellingCohomology
open scoped BigOperators

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ

private def addCoordinateColumns (C : Fin n → Coord) (j : Fin (n+d)) : Coord :=
  Fin.addCases C (fun k => fun i => if i=k then 1 else 0) j

private def keepOld (d : ℕ) : Fin n ↪ Fin (n+d) :=
  ⟨Fin.castAdd d,fun i j h => Fin.ext (congrArg Fin.val h)⟩

private theorem addCoordinateColumns_full (C : Fin n → Coord) :
    realSpanSpace (addCoordinateColumns C) Finset.univ=⊤ := by
  apply le_antisymm le_top
  intro q _
  have h (j : Fin d) :
      addCoordinateColumns C (Fin.natAdd n j)∈realSpanSpace (addCoordinateColumns C) Finset.univ :=
    Submodule.subset_span ⟨_,Finset.mem_univ _,rfl⟩
  have sum : (∑ j, q j • addCoordinateColumns C (Fin.natAdd n j))=q := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,addCoordinateColumns,Fin.addCases_right]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne; simp [Ne.symm ne]
    · simp
  rw [← sum]
  exact (realSpanSpace (addCoordinateColumns C) Finset.univ).sum_mem
    (fun j _ => (realSpanSpace (addCoordinateColumns C) Finset.univ).smul_mem (q j) (h j))

private theorem addCoordinateColumns_independent (C : Fin n → Coord) (J : Finset (Fin n))
    (ind : FaceIndependent C J) :
    FaceIndependent (addCoordinateColumns C) (J.map (keepOld d)) := by
  classical
  intro w ws eq
  let u : Fin n → ℝ := fun j => w (Fin.castAdd d j)
  have right (j : Fin d) : w (Fin.natAdd n j)=0 := by
    by_contra nz
    obtain ⟨i,hi,same⟩ := Finset.mem_map.mp (ws ((mem_weightSupport _ _).mpr nz))
    have val := congrArg Fin.val same
    change i.val=n+j.val at val
    have := i.isLt
    omega
  have left : weightSupport u⊆J := by
    intro j hj
    have mem := ws ((mem_weightSupport _ _).mpr ((mem_weightSupport u j).mp hj))
    obtain ⟨i,hi,ie⟩ := Finset.mem_map.mp mem
    rwa [(keepOld d).injective ie] at hi
  have combo : combination (addCoordinateColumns C) w=combination C u := by
    change (∑ j : Fin (n+d), w j • addCoordinateColumns C j)=∑ i : Fin n, u i • C i
    rw [Fin.sum_univ_add]
    simp [right,addCoordinateColumns,u]
  have zero := ind u left (combo.symm.trans eq)
  funext j
  refine Fin.addCases (fun i => ?_) right j
  exact congrFun zero i

/-- Complete an independent real face to a coordinate chart by appending
the standard coordinate vectors and selecting a full basis containing
the original face. The distinguished chart indices pick out exactly the
face columns, with no choices in their count. -/
theorem real_annihilator_chart (C : Fin n → Coord) (J : Finset (Fin n)) (ind : FaceIndependent C J) :
    ∃ (D : Coord →ₗ[ℝ] Coord) (b : Fin d → Coord) (A : Finset (Fin d)),
      (∀ q, (∑ i, D q i • b i)=q) ∧
      (∀ i j, D (b i) j=if j=i then 1 else 0) ∧
      A.card=J.card ∧
      (∀ i∈A, ∃ j∈J, b i=C j) ∧ (∀ j∈J, ∃ i∈A, C j=b i) := by
  classical
  let C' := addCoordinateColumns C
  let J' := J.map (keepOld d)
  obtain ⟨B,inc,bInd,rank⟩ := real_full_basis_extension C' (addCoordinateColumns_full C) J'
    (addCoordinateColumns_independent C J ind)
  let L := faceWord B
  have len : L.length=d := (faceWord_length B).trans rank
  have indices : L.toFinset=B := faceWord_set B
  let e (i : Fin d) := L.get ⟨i.val,by rw [len]; exact i.isLt⟩
  let b (i : Fin d) := C' (e i)
  let A := Finset.univ.filter (fun j => e j∈J')
  have equate (i : Fin d) : e i∈B := indices ▸ List.mem_toFinset.mpr (List.get_mem _ _)
  have inj : Function.Injective e := by
    intro i j eq
    exact Fin.ext (congrArg Fin.val ((List.get_inj_iff (faceWord_nodup B)).mp eq))
  have onto (j : Fin (n+d)) (hj : j∈B) : ∃ i, e i=j := by
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (indices.symm ▸ hj))
    exact ⟨⟨i.val,by rwa [← len]⟩,eq⟩
  let F := basisEval (basisMatrix C' L len)
  have finj : Function.Injective F := basisEval_embedding C' L len (faceWord_nodup B) (by rwa [indices])
  let E := LinearEquiv.ofBijective F ⟨finj,(LinearMap.injective_iff_surjective F).mp finj⟩
  let D := E.symm.toLinearMap
  have line (a : Coord) : F a=∑ j, a j • b j := by
    funext i
    change (∑ j, b j i*a j)=(∑ j, a j • b j) i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨D,b,A,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro q
    rw [← line]
    exact E.apply_symm_apply q
  · intro i j
    let v : Coord := fun k => if k=i then 1 else 0
    have hit : F v=b i := by
      rw [line,Finset.sum_eq_single i]
      · simp [v]
      · intro k _ ne; simp [v,ne]
      · simp
    change E.symm (b i) j=v j
    rw [← hit]
    exact congrFun (E.symm_apply_apply v) j
  · rw [← Finset.card_map (f := keepOld d) (s := J)]
    apply Finset.card_bij (fun i _ => e i)
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ same; exact inj same
    · intro j hj
      obtain ⟨i,eq⟩ := onto j (inc hj)
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hj⟩,eq⟩
  · intro i ai
    obtain ⟨j,hj,ej⟩ := Finset.mem_map.mp (Finset.mem_filter.mp ai).2
    exact ⟨j,hj,by rw [show b i=C' (e i) from rfl,← ej]; simp [C',addCoordinateColumns,keepOld]⟩
  · intro j hj
    obtain ⟨i,eq⟩ := onto (keepOld d j) (inc (Finset.mem_map.mpr ⟨j,hj,rfl⟩))
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ Finset.mem_map.mpr ⟨j,hj,rfl⟩⟩,?_⟩
    rw [show b i=C' (e i) from rfl,eq]
    simp [C',addCoordinateColumns,keepOld]

def columnAnnForms (C : Fin n → Coord) (J : Finset (Fin n)) (r : ℕ) :
    Submodule ℝ (List Coord → ℝ) where
  carrier := {f | IsRealForm r f ∧ ∀ e∈J, ∀ p q, f (p++C e::q)=0}
  zero_mem' := ⟨(realFormSpace Coord r).zero_mem,by simp⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨(realFormSpace Coord r).add_mem hf.1 hg.1,fun e he p q => by simp [hf.2 e he,hg.2 e he]⟩
  smul_mem' := by
    intro c f hf
    exact ⟨(realFormSpace Coord r).smul_mem c hf.1,fun e he p q => by simp [hf.2 e he]⟩

theorem columnAnnForms_dimension (C : Fin n → Coord) (J : Finset (Fin n))
    (ind : FaceIndependent C J) (r : ℕ) :
    Module.finrank ℝ (columnAnnForms C J r)=(d-J.card).choose r := by
  obtain ⟨D,b,A,reconstruct,delta,size,there,back⟩ := real_annihilator_chart C J ind
  have eq : columnAnnForms C J r=annFormSpace b A r := by
    ext f
    change (IsRealForm r f ∧ (∀ e∈J, ∀ p q, f (p++C e::q)=0)) ↔
      (IsRealForm r f ∧ (∀ i∈A, ∀ p q, f (p++b i::q)=0))
    constructor
    · rintro ⟨form,zero⟩
      refine ⟨form,?_⟩
      intro i hi p q
      obtain ⟨j,hj,eq⟩ := there i hi
      rw [eq,zero j hj p q]
    · rintro ⟨form,zero⟩
      refine ⟨form,?_⟩
      intro j hj p q
      obtain ⟨i,hi,eq⟩ := back j hj
      rw [eq,zero i hi p q]
  rw [eq,annForm_dimension D b reconstruct delta,size]

end Papers.RealStress
