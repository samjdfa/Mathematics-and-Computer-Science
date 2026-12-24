import P2_GroupLabelProximity.Proofs.UniformWitness

namespace BasisExchange.P2

open Finset

def exampleA : Finset (Fin 6) := {0,1,2}
def exampleB : Finset (Fin 6) := {3,4,5}

def exampleRed : Set (Finset (Fin 6)) :=
  {T | T.card=3 ∧ (T ∩ exampleA).card % 2=1}

def exampleBlue : Set (Finset (Fin 6)) :=
  {T | T.card=3 ∧ (T ∩ exampleA).card=2}

def exampleReplacements : Fin 3 → Finset (Fin 6) :=
  ![{0,4,5},{1,3,5},{2,3,4}]

private theorem six_partition : exampleA ∪ exampleB=(univ : Finset (Fin 6)) := by decide
private theorem six_disjoint : Disjoint exampleA exampleB := by decide
private theorem size_exampleA : exampleA.card=3 := by decide
private theorem size_exampleB : exampleB.card=3 := by decide

private theorem intersection_label {E : Type} [DecidableEq E] {G : Type}
    [AddCommMonoid G] [One G] (A T : Finset E) :
    (∑ e ∈ T, if e∈A then (1 : G) else 0) = (T∩A).card • (1 : G) := by
  have eq : T.filter (fun e => e∈A)=T∩A := by ext e; simp
  rw [← sum_filter,eq,Finset.sum_const]

/-- The paper's two color classes both exclude the second basis over
integer coefficients. Modulo two detects the red class and modulo
four detects the blue class after the rank sum fixes the affine
coefficient. -/
theorem rank_three_integer_separation :
    incidence exampleB ∉ Submodule.span ℤ (incidence '' exampleRed) ∧
      incidence exampleB ∉ Submodule.span ℤ (incidence '' exampleBlue) := by
  obtain ⟨M,_,uniform⟩ := uniform_basis_matroid 3 exampleA exampleB six_disjoint size_exampleA size_exampleB
  have hB : M.IsBase (exampleB : Set (Fin 6)) := (uniform _).mpr ⟨subset_union_right,size_exampleB⟩
  have pos : 0<exampleB.card := by rw [size_exampleB]; decide
  have allBases (F : Set (Finset (Fin 6))) (sizes : ∀ T∈F, T.card=3) :
      ∀ T∈F, M.IsBase (T : Set (Fin 6)) := by
    intro T hT
    exact (uniform T).mpr ⟨by simp [six_partition],sizes T hT⟩
  constructor
  · intro contradiction
    let label (e : Fin 6) : ZMod 2 := if e∈exampleA then 1 else 0
    have c (T : Finset (Fin 6)) (red : T∈exampleRed) : ∑ e∈T, label e=1 := by
      have odd : (T ∩ exampleA).card % 2=1 := red.2
      change (∑ e ∈ T, if e∈exampleA then (1 : ZMod 2) else 0)=1
      rw [intersection_label,nsmul_eq_mul,mul_one,← ZMod.natCast_mod,odd,Nat.cast_one]
    have e := basis_label_of_mem_span hB pos (allBases exampleRed (fun _ h => h.1)) label 1 c contradiction
    have z : (∑ e∈exampleB, label e)=0 := Finset.sum_eq_zero (fun i hi => by
      simp [label,show i∉exampleA from fun ha => Finset.disjoint_left.mp six_disjoint ha hi])
    rw [z] at e
    exact (zero_ne_one e : False)
  · intro contradiction
    let label (e : Fin 6) : ZMod 4 := if e∈exampleA then 1 else 0
    have c (T : Finset (Fin 6)) (blue : T∈exampleBlue) : ∑ e∈T, label e=2 := by
      change (∑ e ∈ T, if e∈exampleA then (1 : ZMod 4) else 0)=2
      rw [intersection_label,nsmul_eq_mul,mul_one,blue.2]
      rfl
    have e := basis_label_of_mem_span hB pos (allBases exampleBlue (fun _ h => h.1)) label 2 c contradiction
    have z : (∑ e∈exampleB, label e)=0 := Finset.sum_eq_zero (fun i hi => by
      simp [label,show i∉exampleA from fun ha => Finset.disjoint_left.mp six_disjoint ha hi])
    rw [z] at e
    exact (by decide : (0 : ZMod 4)≠2) e

theorem rank_three_replacement_identity :
    (∑ j : Fin 3, incidence (exampleReplacements j))-incidence exampleA =
      (2 : ℤ) • incidence exampleB := by
  funext e
  fin_cases e <;> norm_num [Fin.sum_univ_succ,exampleReplacements,exampleA,exampleB,incidence,Pi.sub_apply,
    Pi.smul_apply,zsmul_eq_mul]

/-- The very same red incidence family contains the second basis
in its rational span. The displayed integer identity becomes a
rational expression after division by two. -/
theorem rank_three_rational_red_membership :
    (fun e => (incidence exampleB e : ℚ)) ∈
      Submodule.span ℚ ((fun T : Finset (Fin 6) => fun e => (incidence T e : ℚ)) '' exampleRed) := by
  let χ (T : Finset (Fin 6)) (e : Fin 6) : ℚ := incidence T e
  let W := Submodule.span ℚ (χ '' exampleRed)
  have redA : exampleA∈exampleRed := by change exampleA.card=3 ∧ (exampleA∩exampleA).card%2=1; decide
  have red (j : Fin 3) : exampleReplacements j∈exampleRed := by
    change (exampleReplacements j).card=3 ∧ ((exampleReplacements j)∩exampleA).card%2=1
    fin_cases j <;> decide
  have sub : (∑ j : Fin 3, χ (exampleReplacements j))-χ exampleA ∈ W := by
    exact W.sub_mem (Submodule.sum_mem W fun j _ => Submodule.subset_span ⟨_,red j,rfl⟩)
      (Submodule.subset_span ⟨_,redA,rfl⟩)
  have eq : (∑ j : Fin 3, χ (exampleReplacements j))-χ exampleA = (2 : ℚ) • χ exampleB := by
    funext e
    have h := congrFun rank_three_replacement_identity e
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul] at h
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,χ]
    exact_mod_cast h
  have recovered : (1/2 : ℚ) • ((∑ j : Fin 3, χ (exampleReplacements j))-χ exampleA) = χ exampleB := by
    rw [eq,smul_smul]
    norm_num
  exact recovered ▸ W.smul_mem (1/2 : ℚ) sub

end BasisExchange.P2
