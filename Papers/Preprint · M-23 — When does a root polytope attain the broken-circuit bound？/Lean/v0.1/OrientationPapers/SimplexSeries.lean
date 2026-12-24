import OrientationPapers.EhrhartCoefficients
import OrientationPapers.RadonIntersection
import OrientationPapers.FaceExpansion

namespace Papers.EhrhartCoefficients

private def addFirst : List ℕ → List ℕ
  | [] => []
  | a::as => (a+1)::as

private theorem addFirst_inj : Function.Injective addFirst := by
  intro x y h
  cases x <;> cases y <;> simp_all [addFirst]

/-- Weak compositions encode all barycentric numerators, including
the slack coefficient of the origin. -/
def weakCompositions : ℕ → ℕ → List (List ℕ)
  | 0,0 => [[]]
  | 0,_+1 => []
  | k+1,0 => [(List.replicate (k+1) 0)]
  | k+1,i+1 => (weakCompositions k (i+1)).map (List.cons 0) ++
      (weakCompositions (k+1) i).map addFirst

private theorem allzero_of_sum_zero (xs : List ℕ) (zero : xs.sum=0) :
    xs=List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have both : a=0 ∧ xs.sum=0 := by simp only [List.sum_cons] at zero; omega
    simp [both.1,ih both.2]

theorem weakCompositions_mem (k i : ℕ) (v : List ℕ) :
    v∈weakCompositions k i ↔ v.length=k ∧ v.sum=i := by
  cases k with
  | zero =>
    cases i <;> cases v <;> simp [weakCompositions]
  | succ k =>
    cases i with
    | zero =>
      constructor
      · intro h
        have eq : v=List.replicate (k+1) 0 := by simpa [weakCompositions] using h
        simp [eq]
      · rintro ⟨l,s⟩
        have eq := allzero_of_sum_zero v s
        rw [l] at eq
        simpa [weakCompositions] using eq
    | succ i =>
      simp only [weakCompositions,List.mem_append,List.mem_map]
      constructor
      · rintro (⟨u,hm,rfl⟩ | ⟨u,hm,rfl⟩)
        · obtain ⟨l,s⟩ := (weakCompositions_mem k (i+1) u).mp hm
          simp [l,s]
        · obtain ⟨l,s⟩ := (weakCompositions_mem (k+1) i u).mp hm
          cases u with
          | nil => simp at l
          | cons a as =>
            simp only [addFirst,List.length_cons,List.sum_cons] at l s ⊢
            omega
      · rintro ⟨l,s⟩
        cases v with
        | nil => simp at l
        | cons a as =>
          cases a with
          | zero =>
            exact Or.inl ⟨as,(weakCompositions_mem k (i+1) as).mpr (by
              simp only [List.length_cons,List.sum_cons,Nat.zero_add] at l s; omega),rfl⟩
          | succ a =>
            exact Or.inr ⟨a::as,(weakCompositions_mem (k+1) i (a::as)).mpr (by
              simp only [List.length_cons,List.sum_cons] at l s ⊢; omega),rfl⟩
termination_by (k,i)

theorem weakCompositions_nodup (k i : ℕ) : (weakCompositions k i).Nodup := by
  cases k with
  | zero => cases i <;> simp [weakCompositions]
  | succ k =>
    cases i with
    | zero => simp [weakCompositions]
    | succ i =>
      rw [weakCompositions]
      apply Graph.append_nd
      · exact Graph.nodup_map (fun x y h => (List.cons.inj h).2) _
          (weakCompositions_nodup k (i+1))
      · exact Graph.nodup_map (fun _ _ h => addFirst_inj h) _
          (weakCompositions_nodup (k+1) i)
      · intro x hx hy
        obtain ⟨a,ha,eq⟩ := List.mem_map.mp hx
        obtain ⟨b,hb,eq'⟩ := List.mem_map.mp hy
        have hb' := ((weakCompositions_mem (k+1) i b).mp hb).1
        cases b with
        | nil => simp at hb'
        | cons b bs =>
          have e := eq.trans eq'.symm
          simp [addFirst] at e
termination_by (k,i)

def simplexSequence (k : ℕ) (i : ℕ) : Int := (weakCompositions k i).length

theorem simplex_difference (k : ℕ) :
    seriesDifference (simplexSequence (k+1))=simplexSequence k := by
  funext i
  cases i with
  | zero => cases k <;> simp [seriesDifference,simplexSequence,weakCompositions]
  | succ i =>
    simp [seriesDifference,simplexSequence,weakCompositions]

def shiftSequence (k : ℕ) (a : ℕ → Int) (i : ℕ) :=
  if k≤i then a (i-k) else 0

theorem seriesDifference_shift (k : ℕ) (a : ℕ → Int) :
    seriesDifference (shiftSequence k a)=shiftSequence k (seriesDifference a) := by
  funext i
  cases i with
  | zero => cases k <;> simp [shiftSequence,seriesDifference]
  | succ i =>
    by_cases q : k≤i
    · have q' : k≤i+1 := by omega
      simp only [seriesDifference,shiftSequence,if_pos q,if_pos q',
        show i+1-k=(i-k)+1 by omega]
    · by_cases last : k≤i+1
      · have eq : k=i+1 := by omega
        subst k
        simp [shiftSequence,seriesDifference]
      · simp [seriesDifference,shiftSequence,q,last]

theorem numerator_shift (r k : ℕ) (a : ℕ → Int) :
    numerator r (shiftSequence k a)=shiftSequence k (numerator r a) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [numerator,ih,seriesDifference_shift]

theorem numerator_simplex (k : ℕ) :
    numerator k (simplexSequence k)=simplexSequence 0 := by
  have together (r k : ℕ) :
      numerator r (simplexSequence (k+r))=simplexSequence k := by
    induction r generalizing k with
    | zero => rfl
    | succ r ih =>
      rw [numerator,show k+(r+1)=(k+1)+r by omega,ih,simplex_difference]
  simpa using together k 0

private theorem numerator_composition (a b : ℕ) (p : ℕ → Int) :
    numerator (a+b) p=numerator b (numerator a p) := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [Nat.add_succ,numerator,ih]

private theorem numerator_delta (k i : ℕ) : numerator k (simplexSequence 0) i=signedBinom k i := by
  have h := numerator_formula k (simplexSequence 0) (i : Int)
  have pulse (j : ℕ) :
      prefix (simplexSequence 0) ((i : Int)-j) = if i=j then 1 else 0 := by
    by_cases eq : i=j
    · subst j; simp [prefix,simplexSequence,weakCompositions]
    · by_cases zj : (0 : Int)≤(i : Int)-j
      · have pos : 0<((i : Int)-j).toNat := by omega
        obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
        simp [prefix,zj,hn,simplexSequence,weakCompositions,eq]
      · simp [prefix,zj,eq]
  simp only [coefficientSum,pulse,Int.mul_ite,Int.mul_one,Int.mul_zero] at h
  by_cases small : i≤k
  · have mem : i∈List.range (k+1) := List.mem_range.mpr (by omega)
    have only : (((List.range (k+1)).map fun j =>
        if i=j then signedBinom k j else 0).sum) = signedBinom k i := by
      let f (j : ℕ) := RadonSupport.delta i (signedBinom k i) j
      have eq (j : ℕ) : (if i=j then signedBinom k j else 0)=f j := by
        by_cases same : i=j <;> simp_all [f,RadonSupport.delta,eq_comm]
      simp_rw [eq]
      have single := RadonSupport.evaluation_single (List.range (k+1)) List.nodup_range
        (fun (_ _ : ℕ) => (1 : Int)) i mem (signedBinom k i) 0
      simpa [RadonSupport.evaluation,f] using single
    simpa [prefix,only] using h
  · have zero : (((List.range (k+1)).map fun j =>
        if i=j then signedBinom k j else 0).sum)=0 := by
      have eq : (List.range (k+1)).map (fun j => if i=j then signedBinom k j else 0) =
          (List.range (k+1)).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro j hj
        have lt := List.mem_range.mp hj
        have ne : i≠j := by omega
        simp [ne]
      rw [eq]
      induction List.range (k+1) with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    simpa [prefix,zero,signedBinom,binom_vanish k i (by omega)] using h

/-- The contribution of all relative interiors with a prescribed
nonzero support J is t^|J|/(1-t)^(|J|+1). Multiplication by
(1-t)^(d+1) yields the exact face term in the Ehrhart numerator. -/
theorem radial_simplex_term (d j i : ℕ) (hj : j≤d) :
    numerator (d+1) (shiftSequence j (simplexSequence (j+1))) i =
      if j≤i then signedBinom (d-j) (i-j) else 0 := by
  rw [numerator_shift,show d+1=(j+1)+(d-j) by omega,
    numerator_composition,numerator_simplex]
  by_cases hi : j≤i
  · simp [shiftSequence,hi,numerator_delta]
  · simp [shiftSequence,hi]

end Papers.EhrhartCoefficients
