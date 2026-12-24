import SmoothEntropyRelease.SubcubeSampler

namespace SmoothEntropyRelease

@[simp] theorem readWire_append_suffix (p s : List F₂) (i : ℕ) :
    (readWire (p++s) (p.length+i)).1=(readWire s i).1 := by
  induction p with
  | nil => simp
  | cons a p ih => simpa [Nat.succ_add,readWire] using ih

theorem readWire_at (s : List F₂) (i : Fin s.length) : (readWire s i.val).1=s.get i := by
  induction s with
  | nil => exact Fin.elim0 i
  | cons a l ih => exact Fin.cases rfl (fun j => ih j) i

theorem readWire_seed {n : ℕ} (s : BitStrings n) (i : Fin n) :
    (readWire (List.ofFn s) i.val).1=s i := by
  simpa using readWire_at (List.ofFn s) (i.cast (List.length_ofFn.symm))

def parallelProducts : List (ℕ × ℕ) → ℕ → List BinaryGate
  | [],_ => []
  | (a,b)::l,o => .product (o+a) (o+b)::parallelProducts l (o+1)

def productOutputs (s : List F₂) (pairs : List (ℕ × ℕ)) : List F₂ :=
  pairs.map fun (i,j) => (readWire s i).1*(readWire s j).1

theorem parallelProducts_result (s p : List F₂) (pairs : List (ℕ × ℕ)) :
    (executeGates (parallelProducts pairs p.length) (p++s)).1=
      (productOutputs s pairs).reverse++p++s := by
  induction pairs generalizing p with
  | nil => simp [executeGates,parallelProducts,productOutputs]
  | cons ab l ih =>
    rcases ab with ⟨a,b⟩
    let y := (readWire s a).1*(readWire s b).1
    have h := ih (y::p)
    simpa [parallelProducts,executeGates,gateStep,productOutputs,y,List.append_assoc] using h

theorem parallelProducts_length (l : List (ℕ × ℕ)) (o : ℕ) :
    (parallelProducts l o).length=l.length := by
  induction l generalizing o with
  | nil => rfl
  | cons p l ih => cases p; simp [parallelProducts,ih]

def selectorPairs (r k : ℕ) := List.ofFn (fun i : Fin k => (0,5+r+i.val))

def subcubeGateSampler (r k pad : ℕ) : GateSampler (3+((r+k)+pad)) (r+k) where
  gates := .product 0 1 :: .product 0 3 :: parallelProducts (selectorPairs r k) 0
  output := Fin.addCases (fun j => k+5+j.val) (fun j => k-1-j.val)

theorem subcubeGate_count (r k pad : ℕ) : (subcubeGateSampler r k pad).gates.length=k+2 := by
  simp [subcubeGateSampler,parallelProducts_length,selectorPairs]

theorem subcubeGate_result (r k pad : ℕ) :
    (subcubeGateSampler r k pad).result=subcubeOutput r k pad := by
  funext seed j
  let e := subcubeSeeds r k pad seed
  let a := e.1 0
  let b := e.1 1
  let c := e.1 2
  let flag := (a*b)*c
  let original := List.ofFn seed
  let base := flag::(a*b)::original
  let gate := subcubeGateSampler r k pad
  let N := 3+((r+k)+pad)
  have sel (i : Fin 3) : (readWire original i.val).1=e.1 i :=
    readWire_seed seed (i.castAdd ((r+k)+pad))
  have data (i : Fin (r+k)) : (readWire original (3+i.val)).1=e.2.1 i :=
    readWire_seed seed ((i.castAdd pad).natAdd 3)
  have head : (executeGates gate.gates original).1=
      (productOutputs base (selectorPairs r k)).reverse++base := by
    have hh := parallelProducts_result base [] (selectorPairs r k)
    change (executeGates (parallelProducts (selectorPairs r k) 0)
      ((gateStep ((gateStep original (.product 0 1)).1::original) (.product 0 3)).1::
        (gateStep original (.product 0 1)).1::original)).1=_
    simpa [base,gateStep,readWire,a,b,c,flag,sel 0,sel 1,sel 2] using hh
  let tail := List.ofFn (fun i : Fin k => flag*e.2.1 (i.natAdd r))
  have houtput : productOutputs base (selectorPairs r k)=tail := by
    unfold productOutputs selectorPairs tail
    rw [List.map_ofFn]
    congr 1
    funext i
    change flag*(readWire original (3+r+i.val)).1=_
    rw [show 3+r+i.val=3+(i.natAdd r).val by simp; omega,data]
  have slen : tail.length=k := List.length_ofFn
  have hflag : flag=(if e.1=fun _ => 1 then 1 else 0) := by
    have hf : ∀ z : BitStrings 3, z 0*z 1*z 2=(if z=fun _ => 1 then 1 else 0) := by decide
    exact hf e.1
  change (readWire (executeGates gate.gates original).1 (gate.output j)).1=_
  rw [head,houtput]
  refine Fin.addCases (motive := fun j : Fin (r+k) =>
    (readWire (tail.reverse++base) (gate.output j)).1=subcubeOutput r k pad seed j) ?_ ?_ j
  · intro i
    have haddr : gate.output (i.castAdd k)=tail.reverse.length+(2+(3+i.val)) := by
      simp [gate,subcubeGateSampler,slen]; omega
    rw [haddr,readWire_append_suffix]
    change (readWire original (3+i.val)).1=_
    rw [data (i.castAdd k)]
    change e.2.1 (i.castAdd k)=(if e.1=(fun _ => 1) then e.2.1 else subcubeMask r k e.2.1) (i.castAdd k)
    split <;> simp [subcubeMask,zeroExtend]
  · intro i
    let j : Fin tail.reverse.length := ⟨k-1-i.val,by simp [slen]; have := i.isLt; omega⟩
    have haddr : gate.output (i.natAdd r)=j.val := by simp [gate,subcubeGateSampler,j]
    rw [haddr]
    have hr := readWire_at (tail.reverse++base)
      (⟨j.val,by simp; have := j.isLt; omega⟩ : Fin (tail.reverse++base).length)
    have hread : (readWire (tail.reverse++base) j.val).1=flag*e.2.1 (i.natAdd r) := by
      rw [hr]
      simp [List.get_eq_getElem,List.getElem_append_left,j.isLt,List.getElem_reverse,tail,j,
        show k-1-(k-1-i.val)=i.val by have := i.isLt; omega]
    rw [hread,hflag]
    change _=(if e.1=(fun _ => 1) then e.2.1 else subcubeMask r k e.2.1) (i.natAdd r)
    split <;> simp [subcubeMask,zeroExtend]

theorem full_support_low_gate_example (r k pad : ℕ) :
    let C := subcubeGateSampler r k pad
    let A := savedSubcube r k
    C.gates.length=k+2 ∧ A.card=2^r ∧ (∀ y,0<circuitLaw C.result y) ∧
      groupMass A (circuitLaw C.result)=7/8+(1/8)*((2:ℝ)^r/(2:ℝ)^(r+k)) := by
  intro C A
  refine ⟨subcubeGate_count _ _ _,?_⟩
  rw [show C.result=subcubeOutput r k pad from subcubeGate_result _ _ _]
  exact subcube_full_support_low _ _ _

end SmoothEntropyRelease
