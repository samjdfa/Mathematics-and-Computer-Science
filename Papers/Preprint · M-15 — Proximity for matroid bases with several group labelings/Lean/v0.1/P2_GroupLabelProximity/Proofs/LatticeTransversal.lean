import P2_GroupLabelProximity.Proofs.QuotientIndex

namespace BasisExchange.P2

open Finset

abbrev IntVector (n : ℕ) := Fin n → ℤ
abbrev IntMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def latticeMap {n : ℕ} (A : IntMatrix n) : IntVector n →ₗ[ℤ] IntVector n where
  toFun := A.mulVec
  map_add' := by simp
  map_smul' := by simp

def Coset {n : ℕ} (A : IntMatrix n) (x y : IntVector n) : Prop :=
  ∃ c : IntVector n, x = y + A.mulVec c

def Transversal {n : ℕ} (A : IntMatrix n) (T : Finset (IntVector n)) : Prop :=
  ∀ x, ∃! y, y ∈ T ∧ Coset A x y

theorem coset_iff_quotient_eq {n : ℕ} (A : IntMatrix n) (x y : IntVector n) :
    Coset A x y ↔ (latticeMap A).range.mkQ x = (latticeMap A).range.mkQ y := by
  have zero : (latticeMap A).range.mkQ (x - y) = 0 ↔ x - y ∈ (latticeMap A).range := by
    first | exact Submodule.Quotient.mk_eq_zero | exact?
  rw [map_sub, sub_eq_zero] at zero
  rw [zero]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by change A.mulVec c = y + A.mulVec c - y; abel⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    change A.mulVec c = x - y at hc
    rw [hc]
    abel

/-- Unique integer representatives give an actual finite quotient of the
same cardinality, independently of the procedure used to find them. -/
theorem quotient_card_of_transversal {n : ℕ} {A : IntMatrix n} {T : Finset (IntVector n)}
    (rep : Transversal A T) :
    ∃ f : Fintype (IntVector n ⧸ (latticeMap A).range),
      @Fintype.card _ f = T.card := by
  classical
  let map : {x // x ∈ T} → IntVector n ⧸ (latticeMap A).range :=
    fun x => (latticeMap A).range.mkQ x
  have bij : Function.Bijective map := by
    constructor
    · intro x y eq
      apply Subtype.ext
      obtain ⟨r, _, uniq⟩ := rep x.val
      have hx : Coset A x.val x.val := ⟨0, by simp⟩
      exact (uniq x.val ⟨x.property, hx⟩).trans
        (uniq y.val ⟨y.property, (coset_iff_quotient_eq _ _ _).mpr eq⟩).symm
    · intro z
      obtain ⟨x, rfl⟩ : ∃ x, (latticeMap A).range.mkQ x = z := by
        first | exact Submodule.mkQ_surjective _ z | exact?
      obtain ⟨y, ⟨hy, hxy⟩, _⟩ := rep x
      exact ⟨⟨y, hy⟩, ((coset_iff_quotient_eq _ _ _).mp hxy).symm⟩
  let equiv := Equiv.ofBijective map bij
  let f := Fintype.ofEquiv {x // x ∈ T} equiv
  letI := f
  exact ⟨f, by simpa using (Fintype.card_congr equiv).symm⟩

def lowerBlock {n : ℕ} (A : IntMatrix (n + 1)) : IntMatrix n :=
  fun i j => A i.succ j.succ

def topContribution {n : ℕ} (A : IntMatrix (n + 1)) (c : IntVector n) : ℤ :=
  ∑ j, A 0 j.succ * c j

theorem block_mulVec {n : ℕ} (A : IntMatrix (n + 1))
    (zeros : ∀ i : Fin n, A i.succ 0 = 0) (a : ℤ) (c : IntVector n) :
    A.mulVec (Fin.cons a c) =
      Fin.cons (A 0 0 * a + topContribution A c) ((lowerBlock A).mulVec c) := by
  funext i
  cases i using Fin.cases
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, topContribution]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, zeros, lowerBlock]

private theorem residue_unique {a r s k : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (rlt : r < (a.natAbs : ℤ)) (slt : s < (a.natAbs : ℤ)) (eq : r - s = a * k) :
    r = s := by
  have abslt : |r - s| < (a.natAbs : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
  have hk : k = 0 := by
    by_contra ne
    have pos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr ne
    have large : a.natAbs ≤ (a * k).natAbs := by
      rw [Int.natAbs_mul]
      simpa using Nat.mul_le_mul_left a.natAbs pos
    have cast : (a.natAbs : ℤ) ≤ ((a * k).natAbs : ℤ) := by exact_mod_cast large
    rw [← eq] at cast
    have abs_eq : ((r - s).natAbs : ℤ) = |r - s| := by
      first | exact Int.natCast_natAbs _ | exact?
    omega
  simp [hk, sub_eq_zero] at eq
  exact eq

/-- For a block-upper-triangular matrix, take the lower-block
representative first. After subtracting its unique compensating vector,
reduce the top entry modulo the absolute pivot. -/
theorem extend_transversal {n : ℕ} (A : IntMatrix (n + 1))
    (zeros : ∀ i : Fin n, A i.succ 0 = 0) (pivot : A 0 0 ≠ 0)
    (injective : Function.Injective (lowerBlock A).mulVec)
    (T : Finset (IntVector n)) (rep : Transversal (lowerBlock A) T) :
    ∃ U : Finset (IntVector (n + 1)), Transversal A U ∧
      U.card = (A 0 0).natAbs * T.card := by
  classical
  let a := A 0 0
  let headTail : ℕ × IntVector n → IntVector (n + 1) := fun p => Fin.cons (p.1 : ℤ) p.2
  let U := (range a.natAbs ×ˢ T).image headTail
  have inject : Function.Injective headTail := by
    intro x y eq
    apply Prod.ext
    · have h := congrFun eq (0 : Fin (n + 1))
      exact_mod_cast h
    · funext j
      exact congrFun eq j.succ
  refine ⟨U, ?_, by simp [U, card_image_of_injective _ inject]⟩
  intro x
  let tail : IntVector n := fun j => x j.succ
  obtain ⟨y, ⟨hy, ⟨c, hcy⟩⟩, unique⟩ := rep tail
  let adjusted := x 0 - topContribution A c
  let r := adjusted % a
  have rnonneg : 0 ≤ r := Int.emod_nonneg _ pivot
  have rlt : r < (a.natAbs : ℤ) := by
    first
    | simpa [r, Int.natCast_natAbs] using Int.emod_lt_abs adjusted pivot
    | exact?
  have cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg rnonneg
  have hrt : r.toNat ∈ range a.natAbs := by
    apply mem_range.mpr
    exact_mod_cast (show (r.toNat : ℤ) < (a.natAbs : ℤ) by rw [cast]; exact rlt)
  let result := headTail (r.toNat, y)
  refine ⟨result, ⟨mem_image.mpr ⟨_, mem_product.mpr ⟨hrt, hy⟩, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨Fin.cons (adjusted / a) c, ?_⟩
    rw [block_mulVec A zeros]
    funext i
    cases i using Fin.cases
    · change x 0 = (r.toNat : ℤ) + (a * (adjusted / a) + topContribution A c)
      rw [cast]
      have div := Int.emod_add_ediv adjusted a
      change r + a * (adjusted / a) = adjusted at div
      dsimp [adjusted] at div
      omega
    · exact congrFun hcy _
  · rintro x' ⟨mem, ⟨d, hd⟩⟩
    obtain ⟨⟨s, y'⟩, hs, rfl⟩ := mem_image.mp mem
    obtain ⟨hs, hy'⟩ := mem_product.mp hs
    let c' : IntVector n := fun j => d j.succ
    have decomp : d = Fin.cons (d 0) c' := by funext j; cases j using Fin.cases <;> rfl
    rw [decomp, block_mulVec A zeros] at hd
    have tailEq : tail = y' + (lowerBlock A).mulVec c' := by
      funext j
      exact congrFun hd j.succ
    have sameTail := unique y' ⟨hy', ⟨c', tailEq⟩⟩
    rw [sameTail] at tailEq
    have cc : c' = c := by
      apply injective
      have eq := tailEq.symm.trans hcy
      exact add_left_cancel eq
    have top := congrFun hd (0 : Fin (n + 1))
    change x 0 = (s : ℤ) + (a * d 0 + topContribution A c') at top
    rw [cc] at top
    have div := Int.emod_add_ediv adjusted a
    change r + a * (adjusted / a) = adjusted at div
    have diff : (s : ℤ) - r = a * (adjusted / a - d 0) := by
      rw [mul_sub]
      dsimp [adjusted] at div
      omega
    have same := residue_unique (a := a) (by positivity : 0 ≤ (s : ℤ)) rnonneg
      (by exact_mod_cast mem_range.mp hs) rlt diff
    apply congrArg headTail
    exact Prod.ext (by exact_mod_cast same.trans cast.symm) sameTail

end BasisExchange.P2
