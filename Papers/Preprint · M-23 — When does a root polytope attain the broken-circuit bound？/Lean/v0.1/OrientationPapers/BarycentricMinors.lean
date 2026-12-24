import OrientationPapers.DependentWords
import OrientationPapers.VolumeDescent

namespace Papers.OrientedMinors

open Papers.FaceQuotientBoundary Papers.RadonSupport

variable {E : Type} [DecidableEq E]

def replacementWord (B : List E) (a p : E) : List E := B.map fun i => if i=a then p else i

private theorem replacementDet_row_agreement (rows : List (E → Int)) (U : List (Option E))
    (f g : (E → Int) → Int) (equal : ∀ r∈rows, f r=g r) :
    replacementDet rows U f=replacementDet rows U g := by
  unfold replacementDet
  congr 1
  apply List.map_congr_left
  intro r hr
  funext i
  cases i <;> simp [extendRow,equal r hr]

private theorem replacementDet_sum_rows (rows : List (E → Int)) (U : List (Option E))
    (distinct : U.Nodup) (present : none∈U) (L : List E) (w : E → Int) :
    replacementDet rows U (fun r => (L.map fun a => w a*r a).sum) =
      (L.map fun a => w a*replacementDet rows U (fun r => r a)).sum := by
  induction L with
  | nil =>
    have z := replacementDet_linear rows U distinct present 0 0 (fun _ => 0) (fun _ => 0)
    simpa only [Int.zero_mul,Int.zero_add,List.map_nil,List.sum_nil] using z
  | cons j L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [show (fun r : E → Int => w j*r j+(L.map fun a => w a*r a).sum) =
      (fun r => w j*r j+1*(L.map fun a => w a*r a).sum) by funext r; rw [Int.one_mul],
      replacementDet_linear rows U distinct present,ih,Int.one_mul]

/-- Cramer's numerator for the literal word obtained by replacing
one designated basis column. A cleared barycentric equation gives
exactly the old determinant times its corresponding weight. -/
theorem replacementWord_det (C : E → Nat → Int) (rows : List Nat) (B : List E)
    (nd : B.Nodup) (a p : E) (ha : a∈B) (w : E → Int) (d : Int)
    (represented : ∀ k, evaluation B C w k=d*C p k) :
    d*determinant (rows.map fun k i => C i k) (replacementWord B a p) =
      w a*determinant (rows.map fun k i => C i k) B := by
  classical
  let R := rows.map fun k i => C i k
  let code (i : E) := if i=a then none else some i
  let U := B.map code
  have inj (i j : E) (h : code i=code j) : i=j := by
    by_cases x : i=a <;> by_cases y : j=a <;> simp_all [code]
  have unique := Papers.Graph.nodup_map inj B nd
  have contains : none∈U := List.mem_map.mpr ⟨a,ha,by simp [code]⟩
  have decode (p : E) : U.map (fun z => z.getD p)=replacementWord B a p := by
    unfold replacementWord
    simp only [U,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro j _
    by_cases e : j=a <;> simp [code,e]
  have refl : replacementWord B a a=B := by
    unfold replacementWord
    trans B.map id
    · apply List.map_congr_left
      intro j _
      by_cases e : j=a <;> simp [e]
    · simp
  have det (p : E) : replacementDet R U (fun r => r p)=determinant R (replacementWord B a p) := by
    rw [← decode p]
    simpa [replacementDet,extendRow,Option.getD] using
      determinant_relabel (fun z : Option E => z.getD p) R U
  have repeated (p : E) (hp : p∈B) (ne : p≠a) : determinant R (replacementWord B a p)=0 := by
    have duplicate : ¬ (replacementWord B a p).Nodup := by
      intro no
      have eq := List.inj_on_of_nodup_map no ha hp
      exact ne (eq (by simp [ne])).symm
    have alt := determinant_alternating R
    exact alternating_zero_duplicate _ alt.1 alt.2 _ duplicate
  have equation : replacementDet R U (fun r => (B.map fun j => w j*r j).sum)=
      replacementDet R U (fun r => d*r p) := by
    apply replacementDet_row_agreement
    intro r hr
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    exact represented k
  have scale : replacementDet R U (fun r => d*r p)=d*replacementDet R U (fun r => r p) := by
    simpa only [Int.zero_mul,Int.add_zero] using
      replacementDet_linear R U unique contains d 0 (fun r => r p) (fun _ => 0)
  have each (j : E) (hj : j∈B) :
      w j*replacementDet R U (fun r => r j)=delta a (w a) j*determinant R B := by
    by_cases e : j=a
    · subst j; rw [det,refl]; simp [delta]
    · rw [det,repeated j hj e]; simp [delta,e]
  rw [replacementDet_sum_rows R U unique contains,scale,det,List.map_congr_left each] at equation
  change evaluation B (fun _ _ => determinant R B) (delta a (w a)) 0=
    d*determinant R (replacementWord B a p) at equation
  rw [evaluation_single B nd _ a ha] at equation
  exact equation.symm

private theorem abs_of_unit_mul (a b : Int) (h : a*a=1) : (a*b).natAbs=b.natAbs := by
  have e := congrArg Int.natAbs h
  simp only [Int.natAbs_mul,Int.natAbs_one] at e
  have s : a.natAbs=1 := by
    by_contra bad
    have p : 1<a.natAbs := by
      have nz : a.natAbs≠0 := fun z => by rw [z] at e; contradiction
      omega
    have h := Nat.mul_le_mul_right a.natAbs (show 2≤a.natAbs by omega)
    rw [e] at h
    omega
  rw [Int.natAbs_mul,s,Nat.one_mul]

/-- Orientation signs from changing the word order do not change
normalized basis volume. -/
theorem determinant_perm_abs (rows : List (E → Int)) (A B : List E) (pm : A.Perm B) :
    (determinant rows A).natAbs=(determinant rows B).natAbs := by
  let f := determinant rows
  let noneCircuit : List E → Prop := fun _ => False
  have alt := determinant_alternating rows
  have form : Descends noneCircuit f := ⟨alt.1,alt.2,fun _ _ _ h => h.elim⟩
  obtain ⟨s,unit,rule⟩ := permutations_oriented (circuit := noneCircuit) pm
  have same : f A=s*f B := by simpa using rule f form [] []
  exact (congrArg Int.natAbs same).trans (abs_of_unit_mul s (f B) unit)

/-- A positive proper coordinate produces the strict volume decrease
for the actual ordered replacement word. -/
theorem replacementWord_smaller (C : E → Nat → Int) (rows : List Nat) (B : List E)
    (nd : B.Nodup) (a p : E) (ha : a∈B) (w : E → Int) (d : Int)
    (represented : ∀ k, evaluation B C w k=d*C p k)
    (positive : 0<w a) (proper : w a<d)
    (nonzero : determinant (rows.map fun k i => C i k) B≠0) :
    determinant (rows.map fun k i => C i k) (replacementWord B a p)≠0 ∧
    (determinant (rows.map fun k i => C i k) (replacementWord B a p)).natAbs <
      (determinant (rows.map fun k i => C i k) B).natAbs :=
  Papers.VolumeDescent.replacement_smaller d (w a) _ _ positive proper nonzero
    (replacementWord_det C rows B nd a p ha w d represented)

end Papers.OrientedMinors
