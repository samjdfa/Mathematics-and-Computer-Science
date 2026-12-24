import MMS.Base
import MMS.Trees

/-!
# Size and choice of parameters
We allow redundant arm/continuation codes in the cardinality upper
bound. This avoids having to prove an exact count after pruning.
-/
namespace MMS.Trees
open Finset
open scoped Classical
noncomputable section

def budget : ℕ → ℕ
  | 0 => 1
  | j+1 => budget j * (2^budget j * 2^budget j)

theorem bpos (f : ℕ) : 1 ≤ budget f := by
  induction f with
  | zero => exact le_rfl
  | succ f ih =>
    rw [budget]
    exact Nat.mul_pos ih (by positivity)

theorem badd (f : ℕ) : budget f + 2^budget f ≤ budget (f+1) := by
  have hb := bpos f
  have ht : budget f < 2^budget f := Nat.lt_two_pow_self
  rw [budget]
  have h1 := Nat.mul_le_mul_right (2^budget f) (show 2 ≤ 2^budget f by omega)
  have h2 := Nat.mul_le_mul_right (2^budget f * 2^budget f) hb
  rw [one_mul] at h2
  omega

theorem bupper (f : ℕ) : budget (f+1) ≤ 2^(3*budget f) := by
  have hh : budget f ≤ 2^budget f := Nat.lt_two_pow_self.le
  rw [budget, show 3*budget f = budget f + (budget f+budget f) by omega, pow_add, pow_add]
  exact Nat.mul_le_mul_right _ hh

theorem grow_bound (T : Forest) (h : ℕ) :
    (grow h T).card ≤ T.card * (2^T.card * 2^T.card) := by
  refine card_biUnion_le_card_mul _ _ _ ?_
  intro x hx
  have hi := idx_lt hx
  have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) (show idx T x + 1 ≤ T.card by omega)
  have hxmul : (range (2^(idx T x+1))).card * 2^T.card ≤ 2^T.card * 2^T.card := by
    rw [card_range]
    exact Nat.mul_le_mul_right _ hp
  refine le_trans (card_biUnion_le_card_mul _ _ _ ?_) hxmul
  intro a ha
  exact card_image_le.trans (by simp)

def slots (h : ℕ) (q : Quota) := ∑ j ∈ range h, q j

theorem slots_add (h K : ℕ) (q : Quota) :
    slots (h+K) (join h q (fun j => 2^j)) ≤ slots h q + 2^K := by
  unfold slots
  rw [sum_range_add]
  apply Nat.add_le_add
  · exact le_of_eq (sum_congr rfl fun _ hi => join_old _ _ (mem_range.mp hi))
  · simp only [join_new]
    suffices (∑ j ∈ range K, 2^j) + 1 = 2^K by omega
    induction K with
    | zero => simp
    | succ K ih => rw [sum_range_succ, pow_succ]; omega

theorem bounds (f : ℕ) :
    (build f).T.card ≤ budget f ∧ (build f).h ≤ budget f ∧
    slots (build f).h (build f).q ≤ budget f := by
  induction f with
  | zero => simp [build, root, budget, slots]
  | succ f ih =>
    obtain ⟨ht,hh,hq⟩ := ih
    have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) ht
    have ha := badd f
    have hx : budget f < 2^budget f := Nat.lt_two_pow_self
    refine ⟨(grow_bound (build f).T (build f).h).trans
      (Nat.mul_le_mul ht (Nat.mul_le_mul hp hp)), ?_, ?_⟩
    · change (build f).h + (build f).T.card ≤ _
      omega
    · exact (slots_add (build f).h (build f).T.card (build f).q).trans
        ((Nat.add_le_add hq hp).trans ha)

def vertices (h : ℕ) (T : Forest) := 1 + ∑ j ∈ range h, (T.image (fun x => x j)).card

theorem vertices_le (h : ℕ) (T : Forest) : vertices h T ≤ 1 + h*T.card := by
  unfold vertices
  apply Nat.add_le_add_left
  simpa only [card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_card_nsmul (range h) (fun j => (T.image fun x => x j).card)
      T.card (fun _ _ => card_image_le)

def stars {d : ℕ} (P : Pair d) :=
  d * (2+P.T.card+P.U.card) + 2 * slots P.h P.q
def threshold (d t p : ℕ) := t + 5*d*(t+5*d+p+1)
def sizeBound (f : ℕ) := 1024 * budget f ^ 8

theorem threshold_le {d : ℕ} (hd : 1 ≤ d) :
    let f := 2*d-1
    let P := extract hd (build f)
    threshold d (stars P) (slots P.h P.q) ≤ sizeBound f := by
  intro f P
  let b := budget f
  have h1 : 1 ≤ b := bpos f
  have hh : P.h ≤ b := (bounds f).2.1
  have hp : slots P.h P.q ≤ b := (bounds f).2.2
  have ht : P.T.card ≤ b := (card_filter_le _ _).trans (bounds f).1
  have hu : P.U.card ≤ b := (card_filter_le _ _).trans (bounds f).1
  have hdf : d ≤ f := by unfold f; omega
  have hdb : d ≤ b := hdf.trans ((build f).height.trans hh)
  have hs : stars P ≤ b*(2+b+b) + 2*b :=
    Nat.add_le_add (Nat.mul_le_mul hdb (by omega)) (by omega)
  have h2 : b ≤ b*b := by simpa using Nat.mul_le_mul_left b h1
  have h3 : stars P ≤ 6*b^3 := by
    have hl : b^2 ≤ b^3 := Nat.pow_le_pow_right h1 (by decide)
    have hq : b*(2+b+b)+2*b = 4*b + 2*b^2 := by ring
    rw [← pow_two] at h2
    omega
  have h4 : b ≤ b^3 := Nat.le_self_pow (by decide) b
  have h5 : 1 ≤ b^3 := h1.trans h4
  have h6 : b^3 ≤ b^8 := Nat.pow_le_pow_right h1 (by decide)
  have h7 : b^4 ≤ b^8 := Nat.pow_le_pow_right h1 (by decide)
  change threshold d (stars P) (slots P.h P.q) ≤ 1024*b^8
  unfold threshold
  calc
    _ ≤ 6*b^3 + 5*b*(13*b^3) :=
      Nat.add_le_add h3 (Nat.mul_le_mul (by omega) (by omega))
    _ = 6*b^3 + 65*b^4 := by ring
    _ ≤ _ := by omega

theorem size_succ (f : ℕ) : sizeBound (f+1) ≤ 2^(sizeBound f) := by
  have hle : budget f ≤ budget f ^ 8 := Nat.le_self_pow (by decide) _
  have h1 := bpos f
  calc
    _ ≤ 2^10 * (2^(3*budget f))^8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bupper f) _)
    _ = 2^(10+3*budget f*8) := by rw [pow_add, pow_mul 2 (3*budget f)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold sizeBound; omega)

theorem size_exp (f : ℕ) : sizeBound (f+1) ≤ 2^(10+3*budget f*8) := by
  calc
    _ ≤ 2^10 * (2^(3*budget f))^8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bupper f) _)
    _ = _ := by rw [pow_add, pow_mul 2 (3*budget f)]

theorem size_tower (f : ℕ) (hf : 3 ≤ f) : sizeBound f ≤ tower (f+2) := by
  induction f, hf using Nat.le_induction with
  | base =>
    have h2 : budget 2 = 1024 := by decide
    have hp : 10+3*budget 2*8 ≤ tower 4 := by rw [h2]; decide
    exact (size_exp 2).trans (Nat.pow_le_pow_right (by decide) hp)
  | succ f hf ih =>
    exact (size_succ f).trans (Nat.pow_le_pow_right (by decide) ih)

theorem threshold_tower {d : ℕ} (hd : 2 ≤ d) :
    let P := extract (show 1 ≤ d by omega) (build (2*d-1))
    threshold d (stars P) (slots P.h P.q) ≤ tower (2*d+1) := by
  intro P
  apply (threshold_le (show 1 ≤ d by omega)).trans
  have hs := size_tower (2*d-1) (by omega)
  rwa [show 2*d-1+2 = 2*d+1 by omega] at hs

theorem params (n d t p : ℕ) (hd : 2 ≤ d) (h : threshold d t p ≤ n) :
    ∃ R e : ℕ, n = 5*(R*d)+(t+e) ∧ t+e+1 < R ∧ p ≤ R*d := by
  let R := (n-t)/(5*d)
  let e := (n-t)%(5*d)
  have he : e < 5*d := Nat.mod_lt _ (by omega)
  have hq : 5*d*R+e = n-t := Nat.div_add_mod _ _
  have ht : t ≤ n := by unfold threshold at h; omega
  have hr : t+5*d+p+1 ≤ R := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 5*d)).mpr
    rw [Nat.mul_comm]
    unfold threshold at h
    omega
  have hdR : R ≤ R*d := by simpa using Nat.mul_le_mul_left R (show 1 ≤ d by omega)
  refine ⟨R,e,?_,by omega,by omega⟩
  rw [show 5*(R*d) = 5*d*R by ring]
  omega

end
end MMS.Trees
