import PmrLogGap.AffinePaths

open scoped BigOperators

namespace PmrLogGap.Affine

variable {v q : ℕ}

def occurrenceCount (occ : Fin v → ℕ) := ∑ i, occ i
def variablePairs (occ : Fin v → ℕ) := ∑ i, max 1 (occ i)

def baseline (occ : Fin v → ℕ) (q : ℕ) :=
  2*variablePairs occ+2*v+4*q-1

def halfWire (occ : Fin v → ℕ) (q g : ℕ) :=
  variablePairs occ+v+2*q+g*q

/-- Shore labels for one copy of the bipartite affine core. The
first block indexes the terminal pair and the separator pairs.
Each subdivision of an odd path adds an equal number of left
and right labels. -/
abbrev CoreShore (occ : Fin v → ℕ) (lit : Fin q → ℕ) (g : ℕ) :=
  Fin (v+q) ⊕ ((Σ i : Fin v, Bool × Fin (max 1 (occ i))) ⊕
  ((Σ j : Fin q, Option (Fin (lit j))) ⊕
  ((Σ j : Fin q, Fin (lit j)) ⊕
  ((Fin q × Fin g) ⊕ ((Σ j : Fin q, Fin (lit j)) × Fin 4 × Fin (halfWire occ q g))))))

private theorem clauseSlots_card (lit : Fin q → ℕ) :
    Fintype.card (Σ j : Fin q, Option (Fin (lit j))) = (∑ j, lit j)+q := by
  simp [Fintype.card_sigma,Finset.sum_add_distrib]

theorem core_shore_count (occ : Fin v → ℕ) (lit : Fin q → ℕ) (g : ℕ)
    (h : (∑ j, lit j) = occurrenceCount occ) :
    Fintype.card (CoreShore occ lit g) =
      (v+q)+2*variablePairs occ+(occurrenceCount occ+q)+occurrenceCount occ+
        q*g+4*occurrenceCount occ*halfWire occ q g := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum]
  rw [clauseSlots_card,Fintype.card_sigma,Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,← Finset.mul_sum,h,variablePairs]
  ring

theorem baseline_odd (occ : Fin v → ℕ) (hq : 0 < q) (g : ℕ) :
    baseline occ q + 2*g*q + 2 = 2*halfWire occ q g+1 := by
  have hq' : 0 < 4*q := by omega
  unfold baseline halfWire
  omega

theorem variablePairs_bound (occ : Fin v → ℕ) :
    variablePairs occ ≤ v+occurrenceCount occ := by
  unfold variablePairs occurrenceCount
  calc
    _ ≤ ∑ i : Fin v, 1+occ i := Finset.sum_le_sum (fun i _ => by omega)
    _ = _ := by simp [Finset.sum_add_distrib]

/-- An explicit absolute reserve suffices for the affine core order
and the odd private return path. -/
theorem core_size_bound (occ : Fin v → ℕ) (lit : Fin q → ℕ) (g : ℕ)
    (hq : 1 ≤ q) (h : (∑ j, lit j) = occurrenceCount occ) :
    let S := v+q+occurrenceCount occ
    Fintype.card (CoreShore occ lit g) ≤ 24*S^2*(1+g) := by
  let S := v+q+occurrenceCount occ
  let w := occurrenceCount occ
  have hV := variablePairs_bound occ
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hW : halfWire occ q g ≤ 2*S+g*S := by
    unfold halfWire
    have hqg := Nat.mul_le_mul_left g (show q ≤ S by dsimp [S]; omega)
    change variablePairs occ+v+2*q+g*q ≤ _
    dsimp [S,w] at *
    omega
  have hMul := Nat.mul_le_mul hW (show w ≤ S by dsimp [S]; omega)
  have hw' : 4*w*halfWire occ q g ≤ 4*S*(2*S+g*S) := by
    calc
      _ = 4*(halfWire occ q g*w) := by ring
      _ ≤ 4*((2*S+g*S)*S) := Nat.mul_le_mul_left _ hMul
      _ = _ := by ring
  have hqg' := Nat.mul_le_mul_right g (show q ≤ S by dsimp [S]; omega)
  have hsmall : (v+q)+2*variablePairs occ+(w+q)+w ≤ 6*S := by dsimp [S,w] at *; omega
  have hSsq : S ≤ S^2 := by nlinarith
  have hgSq := Nat.mul_le_mul_right g hSsq
  rw [core_shore_count occ lit g h]
  change (v+q)+2*variablePairs occ+(w+q)+w+q*g+4*w*halfWire occ q g ≤ _
  nlinarith

/-- The edge and vertex tallies express the exact cycle rank of the
core, return path and padding. Each odd subdivision adds the same
number to the edge and vertex tallies. -/
theorem affine_cycle_rank_count (v q w u g W r pad : ℕ) (hq : 0 < q) :
    let corePairs := v+q + 2*u + (w+q) + w + q*g + 4*w*((W-1)/2)
    let coreEdges := 4*u+2*v+3*(w+q)+(v+q-1)+4*w+2*q*g+4*w*(2*((W-1)/2))
    let vertices := 2*corePairs+2*r+2*pad
    let edges := coreEdges+(2*r+1)+2*pad
    edges+1 = vertices+(v+3*w+1) := by
  dsimp only
  have h' : v+q-1+1=v+q := by omega
  nlinarith

theorem affine_return_parameters (m d B n g U : ℕ)
    (hd : d%2 = 1) (hB : d+3 ≤ 2*B) (hm : m ≤ B) (hn : n%2=0)
    (hRoom : m ≤ n/2-B) :
    let r := (2*B-d)/2
    let pad := n/2-(m+r)
    0 < r ∧ 2*r+1 = 2*B-d ∧ 2*(m+r+pad)=n ∧
      ∀ k, 2*k+1 = d+2*g*U → m ≤ r+1+k ∧ r+1+k=B+g*U := by
  dsimp only
  refine ⟨by omega,by omega,by omega,?_⟩
  intro k hk
  omega

end PmrLogGap.Affine
