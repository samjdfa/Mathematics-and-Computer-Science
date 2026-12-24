import Saf.OrderedTreeRoot

open scoped BigOperators

namespace Saf.OrderedWitness

variable {G : Type*} [Group G]

inductive FVertex
  | source | first | middle | third | sink | short | extraSource | extraMiddle
  deriving DecidableEq, Fintype

inductive FArc
  | long₀ | long₁ | long₂ | long₃ | short₀ | short₁ | extra₀ | extra₁
  deriving DecidableEq, Fintype

open FVertex FArc

/-- The two parallel directed paths and the duplicate two-edge
incoming path in the eight-vertex minus-one-level witness. -/
def fCore (G : Type*) [Group G] : GainDigraph FVertex FArc G where
  tail
    | long₀ => source | long₁ => first | long₂ => middle | long₃ => third
    | short₀ => source | short₁ => short
    | extra₀ => extraSource | extra₁ => extraMiddle
  head
    | long₀ => first | long₁ => middle | long₂ => third | long₃ => sink
    | short₀ => short | short₁ => sink
    | extra₀ => extraMiddle | extra₁ => middle
  gain _ := 1

def longPath : Fin 4 → FArc :=
  ![long₀,long₁,long₂,long₃]

def shortPath : Fin 2 → FArc :=
  ![short₀,short₁]

private def longVertices : Fin 5 → FVertex :=
  ![source,first,middle,third,sink]

private def shortVertices : Fin 3 → FVertex :=
  ![source,short,sink]

private theorem long_incidence (i : Fin 4) :
    (fCore G).tail (longPath i)=longVertices i.castSucc ∧
      (fCore G).head (longPath i)=longVertices i.succ := by fin_cases i <;> exact ⟨rfl,rfl⟩

private theorem short_incidence (i : Fin 2) :
    (fCore G).tail (shortPath i)=shortVertices i.castSucc ∧
      (fCore G).head (shortPath i)=shortVertices i.succ := by fin_cases i <;> exact ⟨rfl,rfl⟩

private def cycleCut (i : Fin 4) (j : Fin 2) : Set FVertex
  | source => True
  | first => 1≤i.val
  | middle => 2≤i.val
  | third => 3≤i.val
  | sink => False
  | short => 1≤j.val
  | extraSource => 2≤i.val
  | extraMiddle => 2≤i.val

/-- Every pair consisting of one edge of each directed path is
exactly a directed cut. Both extra bridges remain on the side of
their common attachment. -/
theorem fCore_cycle_cut (i : Fin 4) (j : Fin 2) :
    DirectedCut (fCore G) (cycleCut i j) ∧
      ∀ e, ((fCore G).tail e∈cycleCut i j ∧ (fCore G).head e∉cycleCut i j) ↔
        e=longPath i ∨ e=shortPath j := by
  have hAcross (e : FArc) :
      ((fCore G).tail e∈cycleCut i j ∧ (fCore G).head e∉cycleCut i j) ↔
        e=longPath i ∨ e=shortPath j := by
    fin_cases i <;> fin_cases j <;> cases e <;>
      simp [fCore,cycleCut,longPath,shortPath]
  refine ⟨⟨⟨longPath i,(hAcross _).mpr (Or.inl rfl)⟩,?_⟩,hAcross⟩
  intro e
  cases e <;> simp [fCore,cycleCut] <;> omega

private theorem directed_path_same_side
    (n : ℕ) (xs : Fin (n+1) → FVertex) (es : Fin n → FArc)
    (hEdges : ∀ i, (fCore G).tail (es i)=xs i.castSucc ∧ (fCore G).head (es i)=xs i.succ)
    (W : Set FVertex) (hW : ∀ e, (fCore G).head e∈W → (fCore G).tail e∈W)
    (hEnds : xs 0∈W ↔ xs (Fin.last n)∈W) :
    ∀ i, xs i∈W ↔ xs 0∈W := by
  have hMono (i j : Fin (n+1)) (hij : i.val≤j.val) (hj : xs j∈W) : xs i∈W := by
    induction hd : j.val-i.val using Nat.strong_induction_on generalizing j with
    | h d ih =>
      by_cases he : i=j
      · simpa [he] using hj
      · let k : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
        have hj' : k.succ=j := Fin.ext (by dsimp [k]; omega)
        have hk : xs k.castSucc∈W := by
          rw [← (hEdges k).1]
          apply hW (es k)
          rw [(hEdges k).2,hj']
          exact hj
        exact ih (k.castSucc.val-i.val) (by dsimp [k]; omega) k.castSucc (by dsimp [k]; omega) hk rfl
  intro i
  exact ⟨hMono 0 i (Nat.zero_le _),
    fun h => hMono i (Fin.last n) (by have := i.isLt; simp; omega) (hEnds.mp h)⟩

private theorem selected_path_same_ends
    (n : ℕ) (xs : Fin (n+1) → FVertex) (es : Fin n → FArc)
    (hEdges : ∀ i, (fCore G).tail (es i)=xs i.castSucc ∧ (fCore G).head (es i)=xs i.succ)
    (J : Set FArc) (W : Set FVertex) (hAll : ∀ i, es i∈J)
    (hW : ∀ e∈J, (fCore G).tail e∈W ↔ (fCore G).head e∈W) :
    xs 0∈W ↔ xs (Fin.last n)∈W := by
  have hAt (i : Fin (n+1)) : xs 0∈W ↔ xs i∈W := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      exact ih.trans (by simpa [(hEdges j).1,(hEdges j).2] using hW (es j) (hAll j))
  exact hAt _

/-- The exact dijoin characterization of the eight-vertex core.
Both extra edges are forced, and at least one complete path on
the cycle is forced. -/
theorem fCore_dijoin (J : Set FArc) :
    Dijoin (fCore G) J ↔
      extra₀∈J ∧ extra₁∈J ∧ ((∀ i, longPath i∈J) ∨ (∀ j, shortPath j∈J)) := by
  classical
  constructor
  · intro h
    have h₀ : extra₀∈J := by
      let S : Set FVertex := {extraSource}
      have hc : DirectedCut (fCore G) S := by
        refine ⟨⟨extra₀,by simp [S,fCore],by simp [S,fCore]⟩,?_⟩
        intro e
        cases e <;> simp [fCore,S]
      obtain ⟨e,he,ht,hh⟩ := h S hc
      cases e <;> simp_all [S,fCore]
    have h₁ : extra₁∈J := by
      let S : Set FVertex := {extraSource,extraMiddle}
      have hc : DirectedCut (fCore G) S := by
        refine ⟨⟨extra₁,by simp [S,fCore],by simp [S,fCore]⟩,?_⟩
        intro e
        cases e <;> simp [fCore,S]
      obtain ⟨e,he,ht,hh⟩ := h S hc
      cases e <;> simp_all [S,fCore]
    refine ⟨h₀,h₁,?_⟩
    by_contra hn
    have hNo : (∃ i, longPath i∉J) ∧ ∃ j, shortPath j∉J := by
      simpa only [not_or,not_forall] using hn
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hNo
    obtain ⟨hc,hCross⟩ := fCore_cycle_cut (G := G) i j
    obtain ⟨e,he,ht,hh⟩ := h (cycleCut i j) hc
    exact ((hCross e).mp ⟨ht,hh⟩).elim (fun rfl => hi he) (fun rfl => hj he)
  · rintro ⟨h₀,h₁,hPath⟩ W hW
    by_contra hn
    have hKeep (e : FArc) (he : e∈J) : (fCore G).tail e∈W ↔ (fCore G).head e∈W :=
      ⟨fun h => by by_contra hn'; exact hn ⟨e,he,h,hn'⟩,hW.2 e⟩
    have hEnd : source∈W ↔ sink∈W := hPath.elim
      (fun h => selected_path_same_ends 4 longVertices longPath (long_incidence (G := G)) J W h hKeep)
      (fun h => selected_path_same_ends 2 shortVertices shortPath (short_incidence (G := G)) J W h hKeep)
    have hLong := directed_path_same_side 4 longVertices longPath (long_incidence (G := G)) W hW.2 hEnd
    have hShort := directed_path_same_side 2 shortVertices shortPath (short_incidence (G := G)) W hW.2 hEnd
    have hAll (x : FVertex) : x∈W ↔ source∈W := by
      cases x with
      | source => rfl
      | first => exact hLong 1
      | middle => exact hLong 2
      | third => exact hLong 3
      | sink => exact hLong 4
      | short => exact hShort 1
      | extraSource => exact (hKeep extra₀ h₀).trans ((hKeep extra₁ h₁).trans (hLong 2))
      | extraMiddle => exact (hKeep extra₁ h₁).trans (hLong 2)
    obtain ⟨e,ht,hh⟩ := hW.1
    exact hh ((hAll ((fCore G).head e)).mpr ((hAll ((fCore G).tail e)).mp ht))

end Saf.OrderedWitness
