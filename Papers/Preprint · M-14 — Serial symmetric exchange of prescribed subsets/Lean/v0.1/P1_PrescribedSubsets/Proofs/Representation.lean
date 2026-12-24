import P1_PrescribedSubsets.Proofs.P1
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The bit-mask oracle of §2 represents linear independence over the binary field. -/
namespace BasisExchange.P1
set_option maxHeartbeats 4000000
open scoped BigOperators
open Finset
abbrev F := ZMod 2
abbrev Vec := Fin 8 → F

def bits (m : Mask) : Vec := fun i => if m.getLsbD i.val then 1 else 0
def unitMask (i : Fin 8) : Mask := (1 : Mask) <<< i.val

theorem bits_injective : Function.Injective bits := by
  intro m n e
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := congrFun e ⟨j,hj⟩
  unfold bits at h
  change (if m.getLsbD j then (1:F) else 0) = (if n.getLsbD j then 1 else 0) at h
  cases hm : m.getLsbD j <;> cases hn : n.getLsbD j <;> simp_all

def maskEquiv : Fin 256 ≃ Mask :=
  { toFun := fun x => BitVec.ofFin x
    invFun := fun x => x.toFin
    left_inv := fun _ => rfl
    right_inv := BitVec.ofFin_toFin }
instance : Fintype Mask := Fintype.ofEquiv (Fin 256) maskEquiv

theorem bits_surjective : Function.Surjective bits := by
  apply ((Fintype.bijective_iff_injective_and_card bits).2 ⟨bits_injective,?_⟩).2
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← Fintype.card_congr maskEquiv, Fintype.card_fin]
  rfl

theorem sub_iff_bits (m n : Mask) :
    sub m n ↔ ∀ i : Fin 8, n.getLsbD i.val = false → bits m i = 0 := by
  constructor
  · intro h i hi
    have hh := congrArg (fun x : Mask => x.getLsbD i.val) h
    change (m &&& n).getLsbD i.val = m.getLsbD i.val at hh
    rw [BitVec.getLsbD_and,hi,Bool.and_false] at hh
    unfold bits
    rw [← hh]
    rfl
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and]
    cases hn : n.getLsbD j
    · have h' := h ⟨j,hj⟩ hn
      simp only [bits] at h'
      cases hm : m.getLsbD j <;> simp_all
    · simp

def Acol (i : Fin 8) : Vec := bits (columns (unitMask i))
def Bcol (i : Fin 8) : Vec := bits (unitMask i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem columns_sum_scalar : ∀ (m : Mask) (i : Fin 8),
    (∑ j : Fin 8, bits m j * Acol j i) = bits (columns m) i := by
  decide +kernel

theorem unit_sum_scalar : ∀ (m : Mask) (i : Fin 8),
    (∑ j : Fin 8, bits m j * Bcol j i) = bits m i := by
  decide +kernel

theorem columns_sum (m : Mask) : ∑ j : Fin 8, bits m j • Acol j = bits (columns m) := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact columns_sum_scalar m i

theorem unit_sum (m : Mask) : ∑ j : Fin 8, bits m j • Bcol j = bits m := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact unit_sum_scalar m i

abbrev Label := Fin 8 ⊕ Fin 8
def column : Label → Vec := Sum.elim Acol Bcol
def selected (a b : Mask) : Label → Prop
  | Sum.inl i => a.getLsbD i.val = true
  | Sum.inr i => b.getLsbD i.val = true
instance (a b : Mask) : DecidablePred (selected a b) := fun j => by
  cases j <;> unfold selected <;> infer_instance

/-- Independence on selected labels is equivalent to the vanishing of every
relation on the whole label set supported on those labels. -/
private theorem li_selected_iff (a b : Mask) :
    LinearIndependent F (fun j : {j // selected a b j} => column j.val) ↔
      ∀ g : Label → F, (∀ j, ¬ selected a b j → g j = 0) →
        (∑ j, g j • column j) = 0 → ∀ j, g j = 0 := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg hsum j
    by_cases hj : selected a b j
    · apply h (fun t => g t.val) _ ⟨j,hj⟩
      rw [← Finset.sum_subtype (p := selected a b) (Finset.univ.filter (selected a b)) (fun t => by simp) (fun t => g t • column t)]
      rw [Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl ?_) hsum
      intro t _
      by_cases ht : selected a b t
      · rw [if_pos ht]
      · rw [if_neg ht,hg t ht,zero_smul]
    · exact hg j hj
  · intro h g hg j
    let f : Label → F := fun t => if ht : selected a b t then g ⟨t,ht⟩ else 0
    have hf : ∀ t, ¬ selected a b t → f t = 0 := by
      intro t ht; simp [f,ht]
    have hs : (∑ t, f t • column t) = 0 := by
      rw [← hg]
      have he : (∑ t : {t // selected a b t}, g t • column t.val) = ∑ t : {t // selected a b t}, f t.val • column t.val := by
        apply Finset.sum_congr rfl
        intro t _; simp [f,t.property]
      rw [he]
      rw [← Finset.sum_subtype (p := selected a b) (Finset.univ.filter (selected a b)) (fun t => by simp) (fun t => f t • column t)]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : selected a b t
      · simp [f,ht]
      · simp [f,ht]
    simpa [f,j.property] using h f hf hs j.val

theorem bits_zero : bits 0 = 0 := by
  funext i; simp [bits]

private theorem add_zero_iff_eq (u v : Vec) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    change u i + v i = 0 at hi
    have he : ∀ a b : F, a+b=0 → a=b := by decide
    exact he _ _ hi
  · rintro rfl
    funext i
    change u i + u i = 0
    exact (by decide : ∀ a : F, a+a=0) _

/-- The mask predicate is exactly linear independence in the representation
with labelled columns in (ZMod 2)^8, including repeated vector values. -/
theorem independent_iff_linearIndependent (a b : Mask) :
    independent a b ↔ LinearIndependent F (fun j : {j // selected a b j} => column j.val) := by
  rw [li_selected_iff]
  constructor
  · intro h g hg hs j
    obtain ⟨m,hm⟩ := bits_surjective (fun i => g (Sum.inl i))
    obtain ⟨n,hn⟩ := bits_surjective (fun i => g (Sum.inr i))
    have ha : sub m a := (sub_iff_bits _ _).2 (by
      intro i hi; rw [hm]; exact hg _ (by change ¬ _ = true; rw [hi]; decide))
    have hb : sub n b := (sub_iff_bits _ _).2 (by
      intro i hi; rw [hn]; exact hg _ (by change ¬ _ = true; rw [hi]; decide))
    have hsum : bits (columns m) + bits n = 0 := by
      rw [← columns_sum, ← unit_sum n,hm,hn]
      exact (Fintype.sum_sum_type (fun j => g j • column j)).symm.trans hs
    have hmn := bits_injective ((add_zero_iff_eq _ _).1 hsum)
    have hz : m = 0 := h m ha (hmn ▸ hb)
    have hn0 : n = 0 := by rw [← hmn,hz]; decide
    cases j with
    | inl i => rw [← congrFun hm i,hz,bits_zero]; rfl
    | inr i => rw [← congrFun hn i,hn0,bits_zero]; rfl
  · intro h m ha hb
    let g : Label → F := Sum.elim (bits m) (bits (columns m))
    have hg : ∀ j, ¬ selected a b j → g j = 0 := by
      intro j hj
      cases j with
      | inl i => exact (sub_iff_bits _ _).1 ha i (by change ¬ _ = true at hj; cases h : a.getLsbD i.val <;> simp_all only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false])
      | inr i => exact (sub_iff_bits _ _).1 hb i (by change ¬ _ = true at hj; cases h : b.getLsbD i.val <;> simp_all only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false])
    have hs : (∑ j, g j • column j) = 0 := by
      rw [Fintype.sum_sum_type]
      change (∑ j : Fin 8, bits m j • Acol j) + (∑ j : Fin 8, bits (columns m) j • Bcol j) = 0
      rw [columns_sum,unit_sum,add_zero_iff_eq]
    apply bits_injective
    rw [bits_zero]
    funext i
    exact h g hg hs (Sum.inl i)

theorem valid_iff_linearIndependent (x y : Mask) :
    valid x y ↔
      LinearIndependent F (fun j : {j // selected (~~~x) y j} => column j.val) ∧
      LinearIndependent F (fun j : {j // selected x (~~~y) j} => column j.val) := by
  unfold valid
  rw [independent_iff_linearIndependent, independent_iff_linearIndependent]


theorem Acol_independent : LinearIndependent F Acol := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  obtain ⟨m,hm⟩ := bits_surjective g
  rw [← hm,columns_sum] at h
  have hc : columns m = 0 := bits_injective (h.trans bits_zero.symm)
  have hz : m = 0 := initial.1 m (by exact (by decide : ∀ m : Mask, sub m (~~~(0:Mask))) m) (by rw [hc]; rfl)
  rw [← hm,hz,bits_zero]
  rfl

theorem Bcol_independent : LinearIndependent F Bcol := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  obtain ⟨m,hm⟩ := bits_surjective g
  rw [← hm,unit_sum] at h
  rw [← hm,h]
  rfl

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

noncomputable def ABasis : Basis (Fin 8) F Vec :=
  basisOfLinearIndependentOfCardEqFinrank (K := F) (V := Vec) Acol_independent
    (Module.finrank_fintype_fun_eq_card F).symm
noncomputable def BBasis : Basis (Fin 8) F Vec :=
  basisOfLinearIndependentOfCardEqFinrank (K := F) (V := Vec) Bcol_independent
    (Module.finrank_fintype_fun_eq_card F).symm

theorem ABasis_columns : ⇑ABasis = Acol := by
  unfold ABasis; exact coe_basisOfLinearIndependentOfCardEqFinrank _ _
theorem BBasis_columns : ⇑BBasis = Bcol := by
  unfold BBasis; exact coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- A fresh-exchange trail whose legality is checked in the actual vector space
rather than through the mask oracle. The labels are still encoded by masks. -/
inductive VectorTrail : Nat → Mask → Mask → Mask → Mask → Prop
  | stop (x y) : VectorTrail 0 x y x y
  | next {n x y a b X Y} : single a → single b → x &&& a = 0 → y &&& b = 0 →
      LinearIndependent F (fun j : {j // selected (~~~(x ||| a)) (y ||| b) j} => column j.val) →
      LinearIndependent F (fun j : {j // selected (x ||| a) (~~~(y ||| b)) j} => column j.val) →
      VectorTrail n (x ||| a) (y ||| b) X Y →
      VectorTrail (n+1) x y X Y

theorem vectorTrail_iff (n : Nat) (x y X Y : Mask) :
    VectorTrail n x y X Y ↔ Trail n x y X Y := by
  constructor
  · intro h
    induction h with
    | stop => exact Trail.stop _ _
    | next ha hb hx hy h₁ h₂ _ ih =>
      exact Trail.next ha hb hx hy ((valid_iff_linearIndependent _ _).2 ⟨h₁,h₂⟩) ih
  · intro h
    induction h with
    | stop => exact VectorTrail.stop _ _
    | next ha hb hx hy hv _ ih =>
      obtain ⟨h₁,h₂⟩ := (valid_iff_linearIndependent _ _).1 hv
      exact VectorTrail.next ha hb hx hy h₁ h₂ ih

theorem no_vector_trail (n : Nat) (Y : Mask) : ¬ VectorTrail n 0 0 15 Y :=
  fun h => no_marked_trail n Y ((vectorTrail_iff _ _ _ _ _).1 h)

theorem vector_full_reversal : VectorTrail 8 0 0 255 255 :=
  (vectorTrail_iff _ _ _ _ _).2 full_reversal

end BasisExchange.P1
