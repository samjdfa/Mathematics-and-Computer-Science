import RB_RandomBases.Proofs.ReserveCode

namespace BasisExchange.RB

open Fintype
open scoped BigOperators

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}

structure FieldEnumeration (K : Type) [Fintype K] where
  elements : List K
  nodup : elements.Nodup
  complete : ∀ x, x ∈ elements

theorem FieldEnumeration.length (A : FieldEnumeration K) : A.elements.length = card K := by
  have he : A.elements.toFinset = Finset.univ := by ext x; simp [A.complete]
  rw [← List.toFinset_card_of_nodup A.nodup,he,Finset.card_univ]

def reserveAlphabet (A : FieldEnumeration K) : (d : ℕ) → List (Rows (Fin d) K)
  | 0 => [0]
  | d+1 => A.elements.flatMap (fun x => (reserveAlphabet A d).map (Fin.cons x))

theorem reserveAlphabet_complete (A : FieldEnumeration K) (d : ℕ) (v : Rows (Fin d) K) :
    v ∈ reserveAlphabet A d := by
  induction d with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ d ih =>
    rw [reserveAlphabet,List.mem_flatMap]
    exact ⟨v 0,A.complete _,List.mem_map.mpr ⟨fun i => v i.succ,ih _,Fin.cons_self_tail v⟩⟩

theorem reserveAlphabet_length (A : FieldEnumeration K) (d : ℕ) :
    (reserveAlphabet A d).length = card K ^ d := by
  induction d with
  | zero => simp [reserveAlphabet]
  | succ d ih =>
    rw [reserveAlphabet,List.length_flatMap]
    simp [ih,A.length,pow_succ,mul_comm]

/-- Two field operations for every coordinate of a dot product. -/
def reserveDot : (d : ℕ) → Rows (Fin d) K → Rows (Fin d) K → K
  | 0, _, _ => 0
  | d+1, u, v => u 0*v 0 + reserveDot d (fun i => u i.succ) (fun i => v i.succ)

theorem reserveDot_eq (d : ℕ) (u v : Rows (Fin d) K) : reserveDot d u v = rowEval u v := by
  rw [rowEval_apply]
  induction d with
  | zero => simp [reserveDot]
  | succ d ih => rw [reserveDot,Fin.sum_univ_succ,ih]

def residualObstructions (S : Finset (ObstructingPair (Fin d) K)) (v : Rows (Fin d) K) :
    Finset (ObstructingPair (Fin d) K) :=
  S.filter fun p => reserveDot d p.val.1 v = 0 ∨ reserveDot d p.val.2 v = 0

theorem residualObstructions_spec (S : Finset (ObstructingPair (Fin d) K)) (v : Rows (Fin d) K) :
    residualObstructions S v = S.filter (SurvivesRow v) := by
  ext p
  simp [residualObstructions,reserveDot_eq,SurvivesRow]

abbrev ReserveCandidate (d : ℕ) (K : Type) [Field K] :=
  Rows (Fin d) K × Finset (ObstructingPair (Fin d) K)

def makeCandidate (S : Finset (ObstructingPair (Fin d) K)) (v : Rows (Fin d) K) :
    ReserveCandidate d K := (v,residualObstructions S v)

def scanReserve (S : Finset (ObstructingPair (Fin d) K)) :
    List (Rows (Fin d) K) → ReserveCandidate d K → ReserveCandidate d K
  | [], best => best
  | v::vs, best =>
    let next := makeCandidate S v
    scanReserve S vs (if next.2.card < best.2.card then next else best)

theorem scanReserve_spec (S : Finset (ObstructingPair (Fin d) K))
    (L : List (Rows (Fin d) K)) (best : ReserveCandidate d K)
    (hbest : best.2 = residualObstructions S best.1) :
    let out := scanReserve S L best
    out.2 = residualObstructions S out.1 ∧ out.2.card ≤ best.2.card ∧
      ∀ v ∈ L, out.2.card ≤ (residualObstructions S v).card := by
  induction L generalizing best with
  | nil => simp [scanReserve,hbest]
  | cons v vs ih =>
    let next := makeCandidate S v
    let b := if next.2.card < best.2.card then next else best
    have hb : b.2 = residualObstructions S b.1 := by
      dsimp [b]
      split <;> simp [next,makeCandidate,hbest]
    have hb₁ : b.2.card ≤ best.2.card := by
      dsimp [b]
      split <;> omega
    have hb₂ : b.2.card ≤ (residualObstructions S v).card := by
      dsimp [b]
      split <;> simp_all [next,makeCandidate]
    obtain ⟨ho,h₁,h₂⟩ := ih b hb
    refine ⟨ho,h₁.trans hb₁,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h₁.trans hb₂
    · exact h₂ w hw

def chooseReserveRow (A : FieldEnumeration K) (S : Finset (ObstructingPair (Fin d) K)) :
    ReserveCandidate d K :=
  scanReserve S (reserveAlphabet A d) (makeCandidate S 0)

theorem chooseReserveRow_reduces (A : FieldEnumeration K) (S : Finset (ObstructingPair (Fin d) K)) :
    let out := chooseReserveRow A S
    out.2 = residualObstructions S out.1 ∧
      (out.2.card : ℝ) ≤ rho (card K) * S.card := by
  obtain ⟨v,hv⟩ := reducing_row S
  obtain ⟨he,_,hmin⟩ := scanReserve_spec S (reserveAlphabet A d) (makeCandidate S 0) rfl
  refine ⟨he,?_⟩
  have hu := hmin v (reserveAlphabet_complete A d v)
  rw [residualObstructions_spec] at hu
  exact (Nat.cast_le.mpr hu).trans hv

structure ReserveOutput (d : ℕ) (K : Type) [Field K] where
  rows : List (Rows (Fin d) K)
  rest : Finset (ObstructingPair (Fin d) K)
  work : ℕ

/-- The seed and each candidate require at most four field operations per
free coordinate per pending obstruction. No dot products are recomputed. -/
def buildReserveRows (A : FieldEnumeration K) : ℕ → Finset (ObstructingPair (Fin d) K) → ReserveOutput d K
  | 0, S => ⟨[],S,0⟩
  | k+1, S =>
    let pair := chooseReserveRow A S
    let out := buildReserveRows A k pair.2
    ⟨pair.1 :: out.rows,out.rest,out.work + (1+(reserveAlphabet A d).length)*S.card*(4*d)⟩

theorem buildReserveRows_spec (A : FieldEnumeration K) (k : ℕ) (S : Finset (ObstructingPair (Fin d) K)) :
    let out := buildReserveRows A k S
    out.rows.length = k ∧ out.rest = survivors S out.rows ∧
      (out.rest.card : ℝ) ≤ rho (card K)^k * S.card ∧
      out.work ≤ k*((1+card K^d)*S.card*(4*d)) := by
  have hρ := (rho_range (q := (card K : ℝ)) (by exact_mod_cast (one_lt_card (α := K)))).1
  induction k generalizing S with
  | zero => simp [buildReserveRows,survivors]
  | succ k ih =>
    let pair := chooseReserveRow A S
    obtain ⟨he,hred⟩ := chooseReserveRow_reduces A S
    obtain ⟨hl,hr,hn,hw⟩ := ih pair.2
    have hsub : pair.2 ⊆ S := by rw [he,residualObstructions_spec]; exact Finset.filter_subset _ _
    have ht : survivors pair.2 (buildReserveRows A k pair.2).rows =
        survivors S (pair.1 :: (buildReserveRows A k pair.2).rows) := by
      rw [he,residualObstructions_spec]
      ext p
      simp [survivors,and_assoc]
    refine ⟨by simp [buildReserveRows,pair,hl],hr.trans ht,?_,?_⟩
    · calc
        _ ≤ rho (card K)^k * pair.2.card := hn
        _ ≤ rho (card K)^k * (rho (card K) * S.card) :=
          mul_le_mul_of_nonneg_left hred (pow_nonneg hρ _)
        _ = _ := by rw [pow_succ,mul_assoc]
    · have hu := Nat.mul_le_mul_left (1+card K^d) (Finset.card_le_card hsub)
      have hw' := hw.trans (Nat.mul_le_mul_left k (Nat.mul_le_mul_right (4*d) hu))
      simp only [buildReserveRows,← pair,reserveAlphabet_length]
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right hw' _

def concreteReserve (A : FieldEnumeration K) (d : ℕ) : ReserveOutput d K :=
  if d = 0 then ⟨[],∅,0⟩ else buildReserveRows A (4*d) Finset.univ

theorem concreteReserve_length (A : FieldEnumeration K) (d : ℕ) :
    (concreteReserve A d).rows.length = 4*d := by
  by_cases h : d = 0
  · simp [concreteReserve,h]
  · simpa [concreteReserve,h] using (buildReserveRows_spec A (4*d)
      (Finset.univ : Finset (ObstructingPair (Fin d) K))).1

def computedReserve (A : FieldEnumeration K) (d : ℕ) : Fin (4*d) → Rows (Fin d) K :=
  fun i => (concreteReserve A d).rows.get (Fin.cast (concreteReserve_length A d).symm i)

theorem computedReserve_intersecting (A : FieldEnumeration K) (d : ℕ) :
    Intersecting (reserveCheck (computedReserve A d)) := by
  apply reserveCheck_intersecting
  intro p
  by_cases h : d = 0
  · subst d
    exact (p.property.1 (Subsingleton.elim _ _)).elim
  · have hs := buildReserveRows_spec A (4*d) (Finset.univ : Finset (ObstructingPair (Fin d) K))
    let S := concreteReserve A d
    have hred : ((survivors Finset.univ S.rows).card : ℝ) ≤
        rho (card K)^(4 * card (Fin d)) * card (ObstructingPair (Fin d) K) := by
      simpa [S,concreteReserve,h,hs.2.1] using hs.2.2.1
    have hd : 0 < card (Fin d) := by simpa using Nat.pos_of_ne_zero h
    obtain ⟨v,hv,ha,hb⟩ := reserve_cover_of_bound hd S.rows hred p
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
    refine ⟨Fin.cast (concreteReserve_length A d) i,?_,?_⟩
    · simpa [computedReserve,S,hi] using ha
    · simpa [computedReserve,S,hi] using hb

theorem concreteReserve_cost (A : FieldEnumeration K) (d : ℕ) :
    (concreteReserve A d).work ≤ 8*(4*d)*d*(card K)^(3*d) := by
  by_cases hd : d = 0
  · simp [concreteReserve,hd]
  · let q := card K
    have hq : 0 < q := card_pos
    have hpair : card (ObstructingPair (Fin d) K) ≤ q^(2*d) := by
      calc
        _ ≤ card (Rows (Fin d) K × Rows (Fin d) K) :=
          card_le_of_injective Subtype.val Subtype.val_injective
        _ = _ := by simp [q,Fintype.card_fun,two_mul,pow_add]
    have hqpow : 1 ≤ q^d := Nat.succ_le_iff.mpr (pow_pos hq _)
    have hsum : 1 + q^d ≤ 2 * q^d := by omega
    have hw := (buildReserveRows_spec A (4*d)
      (Finset.univ : Finset (ObstructingPair (Fin d) K))).2.2.2
    calc
      _ ≤ (4*d)*((1+q^d)*card (ObstructingPair (Fin d) K)*(4*d)) := by
        simpa [concreteReserve,hd,q] using hw
      _ ≤ (4*d)*((2*q^d)*q^(2*d)*(4*d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hsum hpair))
      _ = _ := by rw [show 3*d = d+2*d by omega,pow_add]; ring

end BasisExchange.RB
