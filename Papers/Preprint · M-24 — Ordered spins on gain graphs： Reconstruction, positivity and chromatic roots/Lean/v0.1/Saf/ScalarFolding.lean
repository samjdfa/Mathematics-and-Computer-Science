import Saf.ScalarIntervalWeights

open scoped BigOperators

namespace Saf.Scalar

/-- The exact carry condition uses the actual error bound 3M, so
the number of assignments can be as large as the prescribed width allows. -/
theorem histogram_with_error_bound {A : Type*} [DecidableEq A] (assignments : Finset A)
    (exponent : A → ℕ) (B D e : ℕ) (hB : 0 < B)
    (hbound : ∀ a ∈ assignments, exponent a/B < D)
    (hError : ∀ a ∈ assignments, exponent a%B ≤ e)
    (hcarry : assignments.card * 2^e < 2^B) :
    let f := fun i => ∑ a ∈ assignments.filter (fun a => exponent a/B=i), 2^(exponent a%B)
    (∑ a ∈ assignments, 2^exponent a) = pack (2^B) ((List.range D).map f) ∧
      ∀ i < D, read (2^B) i (∑ a ∈ assignments, 2^exponent a) = f i := by
  classical
  let f := fun i => ∑ a ∈ assignments.filter (fun a => exponent a/B=i), 2^(exponent a%B)
  have hf (i : ℕ) : f i < 2^B := by
    apply lt_of_le_of_lt _ hcarry
    calc
      _ ≤ ∑ a ∈ assignments.filter (fun a => exponent a/B=i), 2^e := by
        exact Finset.sum_le_sum (fun a ha => Nat.pow_le_pow_right (by decide)
          (hError a (Finset.mem_filter.mp ha).1))
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
  have hPack : (∑ a ∈ assignments, 2^exponent a) = pack (2^B) ((List.range D).map f) := by
    rw [pack_range]
    unfold f
    simp only [Finset.sum_filter,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [Finset.sum_eq_single (exponent a/B)]
    · rw [if_pos rfl,← pow_mul,← pow_add,Nat.mod_add_div]
    · exact fun j _ h => if_neg h.symm
    · exact fun h => (h (Finset.mem_range.mpr (hbound a ha))).elim
  refine ⟨hPack,fun i hi => ?_⟩
  rw [hPack,read_pack _ _ (by positivity)]
  · simp [List.getElem?_eq_getElem,hi]
  · rintro _ hd
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    exact hf j

/-- A residue of the form B*h+δ gives the exact remainder δ and
the quotient's code modulo R. -/
theorem split_exponent (B R w h δ : ℕ) (hδ : δ < B) (hh : h < R)
    (hr : (w : ZMod (B*R)) = ((B*h+δ:ℕ):ZMod (B*R))) :
    w%B = δ ∧ (w/B)%R = h := by
  have hR : 0<R := by omega
  have hB : 0<B := by omega
  haveI : NeZero (B*R) := ⟨Nat.mul_ne_zero hB.ne' hR.ne'⟩
  have hSmall : B*h+δ < B*R := by
    have hp : B*(h+1) ≤ B*R := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at hp
    omega
  have hRes := congrArg ZMod.val hr
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hSmall] at hRes
  let q := w/(B*R)
  have hDecomp := Nat.mod_add_div w (B*R)
  rw [hRes] at hDecomp
  have he : w = δ+B*(h+R*q) := by
    dsimp [q]
    rw [← hDecomp]
    ring
  rw [he]
  obtain ⟨h₁,h₂⟩ := div_mod_step B δ (h+R*q) hδ
  rw [h₁,h₂,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
  exact ⟨rfl,rfl⟩

/-- Fold the exact digit bins by their code residues, recovering
the separate sum of powers of the errors as an ordinary integer. -/
theorem exact_folded_histogram {A : Type*} [DecidableEq A] (S : Finset A)
    (w H δ : A → ℕ) (B R D e : ℕ) (hB : 0 < B)
    (hCarry : S.card*2^e < 2^B)
    (hBin : ∀ a ∈ S, w a/B < D)
    (hδ : ∀ a ∈ S, δ a ≤ e ∧ δ a < B)
    (hH : ∀ a ∈ S, H a < R)
    (hResidue : ∀ a ∈ S, (w a : ZMod (B*R)) = ((B*H a+δ a:ℕ):ZMod (B*R)))
    (k : ℕ) :
    (∑ i ∈ (Finset.range D).filter (fun i => i%R=k), read (2^B) i (∑ a ∈ S, 2^w a)) =
      ∑ a ∈ S.filter (fun a => H a=k), 2^δ a := by
  classical
  have hSplit (a : A) (ha : a ∈ S) : w a%B = δ a ∧ (w a/B)%R = H a :=
    split_exponent B R (w a) (H a) (δ a) (hδ a ha).2 (hH a ha) (hResidue a ha)
  obtain ⟨_,hRead⟩ := histogram_with_error_bound S w B D e hB hBin
    (fun a ha => (hSplit a ha).1.trans_le (hδ a ha).1) hCarry
  calc
    _ = ∑ i ∈ (Finset.range D).filter (fun i => i%R=k),
        ∑ a ∈ S.filter (fun a => w a/B=i), 2^(w a%B) := by
      exact Finset.sum_congr rfl (fun i hi => hRead i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
    _ = _ := by
      rw [Finset.sum_filter]
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [Finset.sum_eq_single (w a/B)]
      · simp [hSplit a ha]
      · intro i _ hi
        simp [hi.symm]
      · exact fun hn => (hn (Finset.mem_range.mpr (hBin a ha))).elim

end Saf.Scalar
