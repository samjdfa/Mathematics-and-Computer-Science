import Mathlib
import P2_GroupLabelProximity.Proofs.Reduction

namespace BasisExchange.P2

open Finset

variable {E ι : Type} [Fintype E] [DecidableEq E]

def incidence (T : Finset E) : E → ℤ := fun e => if e ∈ T then 1 else 0

def entrySum (x : E → ℤ) : ℤ := ∑ e, x e

theorem entrySum_incidence (T : Finset E) : entrySum (incidence T) = T.card := by
  classical
  unfold entrySum incidence
  rw [← sum_filter]
  simp

theorem incidence_as_sum (T : Finset E) :
    (∑ e ∈ T, incidence ({e} : Finset E)) = incidence T := by
  classical
  ext x
  simp only [Finset.sum_apply, incidence, mem_singleton]
  by_cases h : x ∈ T
  · rw [if_pos h, sum_eq_single x]
    · simp
    · intro b _ ne
      simp [Ne.symm ne]
    · simp [h]
  · rw [if_neg h]
    exact sum_eq_zero fun b hb => if_neg (fun eq => h (by simpa only [eq] using hb))

variable {G : Type} [AddCommGroup G]

def labelEval (ψ : E → G) (x : E → ℤ) : G := ∑ e, x e • ψ e

theorem labelEval_incidence (ψ : E → G) (T : Finset E) :
    labelEval ψ (incidence T) = ∑ e ∈ T, ψ e := by
  classical
  simp only [labelEval, incidence, ite_smul, one_zsmul, zero_zsmul]
  rw [← sum_filter]
  simp

/-- A combination of incidence vectors of equally sized bases all
carrying the same label sum has the same affine coefficient on both
the rank sum and the label sum. -/
theorem span_label_sum {M : Matroid E} {basis : Finset E}
    (hB : M.IsBase (basis : Set E)) {F : Set (Finset E)}
    (bases : ∀ T ∈ F, M.IsBase (T : Set E))
    (ψ : E → G) (f : G) (color : ∀ T ∈ F, (∑ e ∈ T, ψ e) = f)
    {x : E → ℤ} (hx : x ∈ Submodule.span ℤ (incidence '' F)) :
    ∃ z : ℤ, entrySum x = z * basis.card ∧ labelEval ψ x = z • f := by
  classical
  let P (x : E → ℤ) := ∃ z : ℤ, entrySum x = z * basis.card ∧ labelEval ψ x = z • f
  change P x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, hT, rfl⟩ := hx
    refine ⟨1, ?_, ?_⟩
    · simp [entrySum_incidence, bases_card_eq (bases T hT) hB]
    · simpa [labelEval_incidence] using color T hT
  | zero =>
    exact ⟨0, by simp [entrySum], by simp [labelEval]⟩
  | add x y hx hy px py =>
    obtain ⟨a, pa, qa⟩ := px
    obtain ⟨b, pb, qb⟩ := py
    refine ⟨a + b, ?_, ?_⟩
    · change entrySum (x + y) = _
      unfold entrySum at *
      simp only [Pi.add_apply, sum_add_distrib]
      rw [pa, pb, add_mul]
    · change labelEval ψ (x + y) = _
      unfold labelEval at *
      simp only [Pi.add_apply, add_zsmul, sum_add_distrib]
      rw [qa, qb]
  | smul a x hx px =>
    obtain ⟨z, hz, hw⟩ := px
    refine ⟨a * z, ?_, ?_⟩
    · change entrySum (a • x) = _
      unfold entrySum at *
      simp only [Pi.smul_apply, zsmul_eq_mul, ← mul_sum]
      rw [hz, mul_assoc]
    · change labelEval ψ (a • x) = _
      unfold labelEval at *
      simp only [Pi.smul_apply, zsmul_eq_mul, mul_zsmul, ← smul_sum]
      rw [hw, mul_zsmul]

/-- Positive rank forces the affine coefficient to be one when the
combination is itself the incidence vector of a basis. -/
theorem basis_label_of_mem_span {M : Matroid E} {B : Finset E}
    (hB : M.IsBase (B : Set E)) (positive : 0 < B.card) {F : Set (Finset E)}
    (bases : ∀ T ∈ F, M.IsBase (T : Set E))
    (ψ : E → G) (f : G) (color : ∀ T ∈ F, (∑ e ∈ T, ψ e) = f)
    (h : incidence B ∈ Submodule.span ℤ (incidence '' F)) :
    (∑ e ∈ B, ψ e) = f := by
  obtain ⟨z, size, value⟩ := span_label_sum hB bases ψ f color h
  rw [entrySum_incidence] at size
  rw [labelEval_incidence] at value
  have rank_ne : (B.card : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  have z_eq : z = 1 := by
    have zero : (z - 1) * (B.card : ℤ) = 0 := by rw [sub_mul, one_mul, ← size, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right rank_ne)
  simpa [z_eq] using value

def OtherBasis (M : Matroid E) (B : Finset E) :=
  { T : Finset E // M.IsBase (T : Set E) ∧ T ≠ B }

def colorFamily {M : Matroid E} {B : Finset E}
    (color : OtherBasis M B → ι) (i : ι) : Set (Finset E) :=
  { T | ∃ t : OtherBasis M B, (t : Finset E) = T ∧ color t = i }

def colorSpan {M : Matroid E} {B : Finset E}
    (color : OtherBasis M B → ι) (i : ι) : Submodule ℤ (E → ℤ) :=
  Submodule.span ℤ (incidence '' colorFamily color i)

/-- The certificate direction of Theorem 5.2. Use the violated coordinate
as the basis color, and use the affine coefficient to exclude B. -/
theorem color_span_of_unique [Fintype ι] [DecidableEq ι]
    {G : ι → Type} [∀ i, AddCommGroup (G i)] {M : Matroid E} {B : Finset E}
    (ψ : E → (i : ι) → G i) (f : (i : ι) → G i)
    (positive : 0 < B.card) (hB : Feasible M univ ψ f B)
    (unique : ∀ T, Feasible M univ ψ f T → T = B) :
    ∃ color : OtherBasis M B → ι, ∀ i, incidence B ∉ colorSpan color i := by
  classical
  have violates : ∀ T : OtherBasis M B, ∃ i, (∑ e ∈ (T : Finset E), ψ e i) = f i := by
    intro T
    by_contra! no
    apply T.2.2
    exact unique T ⟨T.2.1, fun i _ => no i⟩
  choose color eq using violates
  refine ⟨color, ?_⟩
  intro i inSpan
  apply hB.2 i (mem_univ _)
  apply basis_label_of_mem_span hB.1 positive _ (fun e => ψ e i) (f i) _ inSpan
  · rintro T ⟨U, rfl, _⟩
    exact U.2.1
  · rintro T ⟨U, rfl, hc⟩
    simpa only [hc] using eq U

/-- The integer-span certificate yields a uniquely feasible basis with
zero forbidden values, using the indicated quotient groups. -/
theorem unique_of_color_span [Fintype ι] [DecidableEq ι]
    {M : Matroid E} {B : Finset E} (hB : M.IsBase (B : Set E))
    (color : OtherBasis M B → ι) (outside : ∀ i, incidence B ∉ colorSpan color i) :
    ∃ ψ : E → (i : ι) → ((E → ℤ) ⧸ colorSpan color i),
      Feasible M univ ψ 0 B ∧ ∀ T, Feasible M univ ψ 0 T → T = B := by
  classical
  let ψ := fun e i => (colorSpan color i).mkQ (incidence ({e} : Finset E))
  have eq (T : Finset E) (i : ι) :
      (∑ e ∈ T, ψ e i) = (colorSpan color i).mkQ (incidence T) := by
    rw [← incidence_as_sum T, map_sum]
    rfl
  have zero (T : Finset E) (i : ι) :
      (colorSpan color i).mkQ (incidence T) = 0 ↔ incidence T ∈ colorSpan color i := by
    first | exact Submodule.Quotient.mk_eq_zero | exact?
  refine ⟨ψ, ⟨hB, ?_⟩, ?_⟩
  · intro i _ h
    rw [eq] at h
    exact outside i ((zero B i).mp h)
  · intro T ok
    by_contra ne
    let v : OtherBasis M B := ⟨T, ok.1, ne⟩
    have mem : incidence T ∈ colorSpan color (color v) :=
      Submodule.subset_span ⟨T, ⟨v, rfl, rfl⟩, rfl⟩
    exact ok.2 (color v) (mem_univ _) ((eq T (color v)).trans ((zero T _).mpr mem))

end BasisExchange.P2
