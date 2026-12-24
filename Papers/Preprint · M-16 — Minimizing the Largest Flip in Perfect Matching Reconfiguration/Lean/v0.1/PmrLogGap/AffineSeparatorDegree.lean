import PmrLogGap.AffineOutputDegree

namespace PmrLogGap.Affine.Core

open BipartiteReach

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

private def previousBlock (i : Fin (v+q)) : Fin (v+q) :=
  ⟨if i.val=0 then v+q-1 else i.val-1,by
    have := i.isLt
    split <;> omega⟩

private theorem previous_following (i : Fin (v+q)) : previousBlock (following i)=i := by
  apply Fin.ext
  have hi := i.isLt
  change (if (i.val+1)%(v+q)=0 then v+q-1 else (i.val+1)%(v+q)-1)=i.val
  by_cases h : i.val+1<v+q
  · rw [Nat.mod_eq_of_lt h,if_neg (by omega)]
    omega
  · rw [show i.val+1=v+q by omega,Nat.mod_self,if_pos rfl]
    omega

private def optionPosition (last : Bool) (i : Fin v) : Fin (max 1 (occ i)) :=
  ⟨if last then max 1 (occ i)-1 else 0, by have := le_max_left 1 (occ i); cases last <;> simp <;> omega⟩

/-- Exactly one list of variable options or clause options belongs
to each block. At the two ends of an option, only its pair index
can differ. -/
private def optionNeighbors (last : Bool) (i : Fin (v+q)) : List (C (occ := occ) (lit := lit) (g := g)) :=
  if h : i.val<v then
    let k : Fin v := ⟨i.val,h⟩
    [variablePair k false (optionPosition (occ := occ) last k),
      variablePair k true (optionPosition (occ := occ) last k)]
  else
    let k : Fin q := ⟨i.val-v,by have := i.isLt; omega⟩
    clause k none :: List.ofFn (fun j : Fin (lit k) => clause k (some j))

private theorem optionNeighbors_card (last : Bool) (i : Fin (v+q))
    (hLit : ∀ j : Fin q, lit j≤3) :
    (optionNeighbors (occ := occ) (lit := lit) (g := g) last i).length≤4 := by
  unfold optionNeighbors
  split
  · decide
  · simp only [List.length_cons,List.length_ofFn]
    have := hLit ⟨i.val-v,by have := i.isLt; omega⟩
    omega

private theorem variable_mem_options (last : Bool) (i : Fin v) (a : Bool)
    (j : Fin (max 1 (occ i))) (hj : j.val=(optionPosition (occ := occ) last i).val) :
    variablePair i a j ∈ optionNeighbors (lit := lit) (g := g) last (variableBlock i) := by
  have he : j=optionPosition (occ := occ) last i := Fin.ext hj
  subst j
  cases a <;> simp [optionNeighbors,variableBlock,i.isLt]

private theorem clause_mem_options (last : Bool) (i : Fin q) (j : Option (Fin (lit i))) :
    clause i j ∈ optionNeighbors (occ := occ) (g := g) last (clauseBlock i) := by
  have hi : ¬ (clauseBlock (v := v) i).val<v := by dsimp [clauseBlock]; omega
  unfold optionNeighbors
  rw [dif_neg hi]
  have hk : (⟨(clauseBlock (v := v) i).val-v,by have := i.isLt; dsimp [clauseBlock]; omega⟩ : Fin q)=i :=
    Fin.ext (by dsimp [clauseBlock]; omega)
  simp only [hk]
  cases j with
  | none => exact List.mem_cons_self
  | some j => exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

private theorem wireLeft_ne_separator (F : Incidence occ lit) (a : Occurrence lit)
    (t : Fin 4) (i : Fin (v+q)) : wireLeft (g := g) F a t≠separator i := by
  unfold wireLeft
  split_ifs <;> simp [markedVariable,markedClause,privatePair,variablePair,clause,separator]

private theorem wireRight_ne_separator (F : Incidence occ lit) (a : Occurrence lit)
    (t : Fin 4) (i : Fin (v+q)) : wireRight (g := g) F a t≠separator i := by
  unfold wireRight
  split_ifs <;> simp [markedVariable,markedClause,privatePair,variablePair,clause,separator]

private def separatorJoin (i : Fin (v+q)) : List (C (occ := occ) (lit := lit) (g := g)) :=
  if i.val=0 then [] else [separator i]

private theorem separator_degree_arithmetic (i : Fin (v+q)) (ns : List (C (occ := occ) (lit := lit) (g := g)))
    (hN : ns.length≤4) :
    (separatorJoin i++ns).length≤(if i.val=0 then 4 else 5) := by
  by_cases h₀ : i.val=0 <;> simp [separatorJoin,h₀] <;> omega

/-- Every separator has one possible joining edge, in addition
to the options of its following or preceding block. The missing
join at index zero gives both terminal fibers the sharper bound. -/
theorem separator_right_degree (F : Incidence occ lit) (hLit : ∀ j : Fin q, lit j≤3)
    (i : Fin (v+q)) :
    BoundedFiber (fun x => Edge (g := g) F x (separator i)) (if i.val=0 then 4 else 5) := by
  refine ⟨separatorJoin i++optionNeighbors false i,
    separator_degree_arithmetic _ _ (optionNeighbors_card _ _ hLit),?_⟩
  intro x
  generalize he : separator (occ := occ) (lit := lit) (g := g) i = y
  intro h
  cases h <;>
    simp [separator,variablePair,clause,skipPair,wirePair,Ne.symm (wireRight_ne_separator F _ _ i)] at he
  · rename_i j hj
    subst j
    exact List.mem_append_left _ (by simp [separatorJoin,hj])
  · rename_i j a k hk
    subst i
    exact List.mem_append_right _ (variable_mem_options false j a k hk)
  · rename_i j k
    subst i
    exact List.mem_append_right _ (clause_mem_options false j k)

theorem separator_left_degree (F : Incidence occ lit) (hLit : ∀ j : Fin q, lit j≤3)
    (i : Fin (v+q)) :
    BoundedFiber (Edge (g := g) F (separator i)) (if i.val=0 then 4 else 5) := by
  refine ⟨separatorJoin i++optionNeighbors true (previousBlock i),
    separator_degree_arithmetic _ _ (optionNeighbors_card _ _ hLit),?_⟩
  intro y
  generalize he : separator (occ := occ) (lit := lit) (g := g) i = x
  intro h
  cases h <;>
    simp [separator,variablePair,clause,skipPair,wirePair,Ne.symm (wireLeft_ne_separator F _ _ i)] at he
  · rename_i j hj
    subst j
    exact List.mem_append_left _ (by simp [separatorJoin,hj])
  · rename_i j a k hk
    subst i
    apply List.mem_append_right
    rw [previous_following]
    exact variable_mem_options true j a k (by simp [optionPosition]; omega)
  · rename_i j k
    subst i
    apply List.mem_append_right
    rw [previous_following]
    exact clause_mem_options true j k

end PmrLogGap.Affine.Core
