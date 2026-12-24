import Saf.CoefficientCounts

open scoped BigOperators
open Polynomial

namespace Saf.OrderPolynomial

variable {P : Type*} [Fintype P] [PartialOrder P]

def Ordered (strict : Bool) {A B : Type*} [PartialOrder A] [PartialOrder B]
    (f : A → B) : Prop := if strict then StrictMono f else Monotone f

abbrev Maps (P : Type*) [PartialOrder P] (strict : Bool) (q : ℕ) :=
  {f : P → Fin q // Ordered strict f}

abbrev Onto (P : Type*) [PartialOrder P] (strict : Bool) (k : ℕ) :=
  {f : P → Fin k // Ordered strict f ∧ Function.Surjective f}

private theorem ordered_comp {A B C : Type*} [PartialOrder A] [PartialOrder B] [PartialOrder C]
    (strict : Bool) {f : A → B} {g : B → C} (hf : Ordered strict f) (hg : Ordered strict g) :
    Ordered strict (g ∘ f) := by
  cases strict
  · exact Monotone.comp hg hf
  · exact StrictMono.comp hg hf

private theorem ordered_iso {A B : Type*} [PartialOrder A] [PartialOrder B]
    (strict : Bool) (e : A ≃o B) : Ordered strict e := by
  cases strict
  · exact e.monotone
  · exact e.strictMono

private theorem ordered_subtype {A B : Type*} [PartialOrder A] [PartialOrder B]
    (strict : Bool) {S : Set B} {f : A → S} :
    Ordered strict f ↔ Ordered strict (fun a => (f a).val) := by
  cases strict <;> rfl

private noncomputable def imageLevels (f : P → Fin q) := Finset.univ.image f

private theorem imageLevels_card_le (f : P → Fin q) : (imageLevels f).card ≤ Fintype.card P :=
  Finset.card_image_le.trans_eq Finset.card_univ

private noncomputable def compress (strict : Bool) (q : ℕ) (f : Maps P strict q) :
    Σ k : Fin (Fintype.card P+1), {S : Finset (Fin q) // S.card = k.val} × Onto P strict k.val := by
  classical
  let S := imageLevels f.val
  let k : Fin (Fintype.card P+1) := ⟨S.card,by have := imageLevels_card_le f.val; omega⟩
  let e : Fin k.val ≃o S := S.orderIsoOfFin rfl
  let g (a : P) : S := ⟨f.val a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  have hg : Ordered strict g := (ordered_subtype strict).mpr f.property
  refine ⟨k,⟨S,rfl⟩,⟨e.symm ∘ g,ordered_comp strict hg (ordered_iso strict e.symm),?_⟩⟩
  intro i
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (e i).property
  have he : g a = e i := Subtype.ext ha
  exact ⟨a,by change e.symm (g a) = i; rw [he,e.symm_apply_apply]⟩

private noncomputable def expand (strict : Bool) (q : ℕ)
    (data : Σ k : Fin (Fintype.card P+1), {S : Finset (Fin q) // S.card = k.val} × Onto P strict k.val) :
    Maps P strict q := by
  obtain ⟨k,⟨S,hS⟩,g⟩ := data
  let e : Fin k.val ≃o S := S.orderIsoOfFin hS
  exact ⟨fun a => (e (g.val a)).val,
    (ordered_subtype strict).mp (ordered_comp strict g.property.1 (ordered_iso strict e))⟩

private theorem expand_compress (strict : Bool) (q : ℕ) (f : Maps P strict q) :
    expand strict q (compress strict q f) = f := by
  apply Subtype.ext
  funext a
  change (((imageLevels f.val).orderIsoOfFin rfl)
    (((imageLevels f.val).orderIsoOfFin rfl).symm ⟨f.val a,_⟩)).val = f.val a
  rw [OrderIso.apply_symm_apply]

private theorem image_expand (strict : Bool) (q : ℕ)
    (k : Fin (Fintype.card P+1)) (S : Finset (Fin q)) (hS : S.card = k.val)
    (g : Onto P strict k.val) :
    imageLevels (expand strict q ⟨k,⟨S,hS⟩,g⟩).val = S := by
  let e : Fin k.val ≃o S := S.orderIsoOfFin hS
  ext y
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact (e (g.val a)).property
  · intro h
    obtain ⟨a,ha⟩ := g.property.2 (e.symm ⟨y,h⟩)
    apply Finset.mem_image.mpr
    refine ⟨a,Finset.mem_univ _,?_⟩
    change (e (g.val a)).val = y
    rw [ha,e.apply_symm_apply]

private theorem expand_injective (strict : Bool) (q : ℕ) :
    Function.Injective (expand (P := P) strict q) := by
  rintro ⟨k,⟨S,hS⟩,f⟩ ⟨l,⟨T,hT⟩,g⟩ h
  have hST : S = T :=
    ((image_expand strict q k S hS f).symm.trans (congrArg (imageLevels ∘ Subtype.val) h)).trans
      (image_expand strict q l T hT g)
  subst T
  have hkl : k = l := Fin.ext (hS.symm.trans hT)
  subst l
  congr 2
  apply Subtype.ext
  funext a
  let e : Fin k.val ≃o S := S.orderIsoOfFin hS
  have he := congrFun (congrArg Subtype.val h) a
  change (e (f.val a)).val = (e (g.val a)).val at he
  exact e.injective (Subtype.ext he)

noncomputable def occupiedLevelEquiv (strict : Bool) (q : ℕ) :
    Maps P strict q ≃
      Σ k : Fin (Fintype.card P+1), {S : Finset (Fin q) // S.card = k.val} × Onto P strict k.val where
  toFun := compress strict q
  invFun := expand strict q
  left_inv := expand_compress strict q
  right_inv d := expand_injective strict q (expand_compress strict q (expand strict q d))

noncomputable def mapCount (strict : Bool) (q : ℕ) : ℕ := Nat.card (Maps P strict q)
noncomputable def ontoCount (strict : Bool) (k : ℕ) : ℕ := Nat.card (Onto P strict k)

theorem count_by_occupied_levels (strict : Bool) (q : ℕ) :
    mapCount (P := P) strict q =
      ∑ k : Fin (Fintype.card P+1), q.choose k.val * ontoCount (P := P) strict k.val := by
  classical
  unfold mapCount ontoCount
  rw [Nat.card_congr (occupiedLevelEquiv strict q)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_prod]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1
  rw [Fintype.card_subtype]
  have he : (Finset.univ : Finset (Finset (Fin q))).filter (fun S => S.card = k.val) =
      (Finset.univ : Finset (Fin q)).powersetCard k.val := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [he,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

noncomputable def binomial (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * ∏ j ∈ Finset.range k, (X-C (j:ℚ))

private theorem falling_eval_le (n k : ℕ) (h : k ≤ n) :
    (∏ j ∈ Finset.range k, ((n:ℚ)-j)) = (n.descFactorial k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ,ih (by omega),Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega : k ≤ n)]
    ring

private theorem falling_eval_gt (n k : ℕ) (h : n < k) :
    (∏ j ∈ Finset.range k, ((n:ℚ)-j)) = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _)

theorem binomial_eval_nat (n k : ℕ) : (binomial k).eval (n:ℚ) = (n.choose k : ℚ) := by
  simp only [binomial,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  by_cases h : k ≤ n
  · rw [falling_eval_le n k h,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
      inv_mul_cancel_left₀ (by exact_mod_cast (Nat.factorial_ne_zero k))]
  · rw [falling_eval_gt n k (by omega),mul_zero,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

noncomputable def polynomial (strict : Bool) : ℚ[X] :=
  ∑ k : Fin (Fintype.card P+1), C (ontoCount (P := P) strict k.val : ℚ) * binomial k.val

theorem eval_nat (strict : Bool) (q : ℕ) :
    (polynomial (P := P) strict).eval (q:ℚ) = (mapCount (P := P) strict q : ℚ) := by
  rw [count_by_occupied_levels]
  push_cast
  simp [polynomial,binomial_eval_nat,mul_comm]

/-- Equality at every allowed positive level uniquely determines the
whole polynomial, hence determines every integer evaluation. -/
theorem continuation {f g : ℚ[X]} (h : ∀ n : ℕ, 0 < n → f.eval (n:ℚ) = g.eval (n:ℚ)) :
    f = g := by
  classical
  by_contra hne
  have hz : f-g ≠ 0 := sub_ne_zero.mpr hne
  let roots := (f-g).roots.toFinset
  let F (i : Fin (roots.card+1)) : roots :=
    ⟨((i.val+1:ℕ):ℚ),by
      rw [Multiset.mem_toFinset,mem_roots hz]
      simpa [eval_sub] using sub_eq_zero.mpr (h (i.val+1) (Nat.succ_pos _))⟩
  have hF : Function.Injective F := by
    intro i j hij
    apply Fin.ext
    have he := congrArg Subtype.val hij
    change ((i.val+1:ℕ):ℚ) = ((j.val+1:ℕ):ℚ) at he
    exact Nat.succ.inj (by exact_mod_cast he)
  have hc := Fintype.card_le_of_injective F hF
  simpa using hc

end Saf.OrderPolynomial
