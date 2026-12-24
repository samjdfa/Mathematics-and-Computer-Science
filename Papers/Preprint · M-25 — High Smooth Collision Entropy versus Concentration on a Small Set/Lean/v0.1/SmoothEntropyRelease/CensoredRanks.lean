import SmoothEntropyRelease.RankTailTransfer
import SmoothEntropyRelease.RankLikelihood

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

theorem tensor_event_push {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y)
    (p : X → ℝ) {k : ℕ} (E : (Fin k → Y) → Prop) :
    finiteEventMass (tensorLaw p) (fun s => E (f ∘ s)) =
      finiteEventMass (tensorLaw (pushLaw f p)) E := by
  classical
  have hf (y : Fin k → Y) :
      tensorLaw (pushLaw f p) y = ∑ s : Fin k → X, if f ∘ s = y then tensorLaw p s else 0 := by
    unfold tensorLaw pushLaw
    rw [← sum_product_coordinates]
    apply sum_congr rfl
    intro s _
    by_cases h : f ∘ s = y
    · rw [if_pos h]
      exact prod_congr rfl fun i _ => if_pos (congrFun h i)
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  unfold finiteEventMass
  simp_rw [hf]
  have hsum (y : Fin k → Y) :
      (if E y then ∑ s : Fin k → X, if f ∘ s = y then tensorLaw p s else 0 else 0) =
        ∑ s : Fin k → X, if f ∘ s = y then (if E y then tensorLaw p s else 0) else 0 := by
    by_cases h : E y <;> simp [h]
  simp_rw [hsum]
  rw [sum_comm]
  simp

def censorRank {M : ℕ} (j : Fin M) (x : Fin M) : Option (Fin j.val) :=
  if h : x.val < j.val then some ⟨x.val,h⟩ else none

def censoredCDF {J k : ℕ} (s : Fin k → Option (Fin J)) (l : ℕ) : ℝ :=
  (∑ i, match s i with
    | some a => if a.val < l then (1:ℝ) else 0
    | none => 0)/(k:ℝ)

theorem censoredCDF_eq {M k : ℕ} (j : Fin M) (s : Fin k → Fin M) {l : ℕ} (hl : l≤j.val) :
    censoredCDF (censorRank j ∘ s) l = rankCDF s l := by
  unfold censoredCDF rankCDF
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : (s i).val < j.val
  · simp [Function.comp_def,censorRank,h]
  · simp [Function.comp_def,censorRank,h,show ¬(s i).val<l by omega]

def hiddenCount {J k : ℕ} (s : Fin k → Option (Fin J)) : ℕ :=
  (univ.filter fun i => s i=none).card

theorem hiddenCount_fraction {J k : ℕ} (s : Fin k → Option (Fin J)) (hk : 0<k) :
    (hiddenCount s:ℝ)/(k:ℝ) = 1-censoredCDF s J := by
  have ht (i : Fin k) :
      (if s i=none then (1:ℝ) else 0) +
      (match s i with | some a => if a.val<J then (1:ℝ) else 0 | none => 0) = 1 := by
    cases hi : s i with
    | none => simp [hi]
    | some a => simp [hi,a.isLt]
  have h := sum_congr (s := (univ : Finset (Fin k))) rfl (fun i _ => ht i)
  rw [sum_add_distrib,← sum_filter,sum_const] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  unfold hiddenCount censoredCDF
  field_simp [show (k:ℝ) ≠ 0 by exact_mod_cast hk.ne']
  linarith

def tiltRankLaw {M : ℕ} (last : Fin M) (c : ℝ) (x : Fin M) : ℝ :=
  (uniformLaw (Fin M) x + if x=last then c else 0)/(1+c)

theorem tiltRankLaw_probability {M : ℕ} (last : Fin M) {c : ℝ} (hc : 0<c) :
    probability (tiltRankLaw last c) := by
  letI : Nonempty (Fin M) := ⟨last⟩
  have hp := uniformLaw_probability (Fin M)
  constructor
  · intro x
    apply div_nonneg _ (by positivity)
    apply add_nonneg (hp.1 _)
    split <;> positivity
  · simp [tiltRankLaw,←sum_div,sum_add_distrib,hp.2,show 1+c ≠ 0 by positivity]

private theorem none_censor_mass {M : ℕ} (j : Fin M) :
    pushLaw (censorRank j) (uniformLaw (Fin M)) none=1-(j:ℝ)/M := by
  have hcmp (x : Fin M) : censorRank j x=none ↔ ¬x.val<j.val := by simp [censorRank]
  have hc := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin M)))
    (p := fun x => x.val<j.val)
  rw [prefix_rank_card j.isLt.le,card_univ,Fintype.card_fin] at hc
  have hr : (j.val:ℝ)+(((univ : Finset (Fin M)).filter fun x => ¬x.val<j.val).card:ℝ)=M :=
    by exact_mod_cast hc
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  simp only [pushLaw,hcmp,uniformLaw,uniformHeight,Fintype.card_fin,←sum_filter,
    sum_const,nsmul_eq_mul]
  field_simp [hM] <;> linarith

theorem push_tilt_censor {M : ℕ} (last j : Fin M) (hj : j≤last) {c : ℝ}
    (hc : 0<c) (o : Option (Fin j.val)) :
    let q := 1-(j:ℝ)/M
    pushLaw (censorRank j) (tiltRankLaw last c) o =
      pushLaw (censorRank j) (uniformLaw (Fin M)) o *
        ((if o=none then 1+c/q else 1)/(1+c)) := by
  intro q
  have hM : 0 < (M:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hM).mpr (by exact_mod_cast j.isLt))
  have hlast : censorRank j last=none := by simp [censorRank,not_lt.mpr hj]
  have hpush : pushLaw (censorRank j) (tiltRankLaw last c) o =
      (pushLaw (censorRank j) (uniformLaw (Fin M)) o + if o=none then c else 0)/(1+c) := by
    have hcoord (x : Fin M) :
        (if censorRank j x=o then tiltRankLaw last c x else 0) =
          ((if censorRank j x=o then uniformLaw (Fin M) x else 0) +
           (if x=last then (if o=none then c else 0) else 0))/(1+c) := by
      by_cases hx : x=last
      · subst x
        by_cases ho : o=none <;> simp_all [tiltRankLaw,eq_comm]
      · by_cases he : censorRank j x=o <;> simp [tiltRankLaw,hx,he]
    simp only [pushLaw,hcoord,←sum_div,sum_add_distrib]
    simp
  rw [hpush]
  cases o with
  | none =>
    rw [none_censor_mass]
    change (q+_)/(1+c) = q*(_/(1+c))
    simp
    field_simp [hq.ne',show 1+c ≠ 0 by positivity] <;> ring
  | some a => simp [div_eq_mul_inv]

def censoredFirst {M k : ℕ} (ε : ℝ) (j : Fin M) (y : Fin k → Option (Fin j.val)) : Prop :=
  ε < (j:ℝ)/M-censoredCDF y j.val ∧
    ∀ l < j.val, (l:ℝ)/M-censoredCDF y l ≤ ε

def rankFirst {M k : ℕ} (ε : ℝ) (j : Fin M) (s : Fin k → Fin M) : Prop :=
  ε < (j:ℝ)/M-rankCDF s j.val ∧ ∀ l<j.val, (l:ℝ)/M-rankCDF s l ≤ ε

theorem rankFirst_censor {M k : ℕ} (ε : ℝ) (j : Fin M) (s : Fin k → Fin M) :
    censoredFirst ε j (censorRank j ∘ s) ↔ rankFirst ε j s := by
  unfold censoredFirst rankFirst
  rw [censoredCDF_eq _ _ le_rfl]
  apply and_congr_right
  intro _
  exact forall_congr' fun l => forall_congr' fun hl => by rw [censoredCDF_eq _ _ hl.le]

def negativeRankCrossing {M k : ℕ} (ε : ℝ) (s : Fin k → Fin M) : Prop :=
  ∃ j : Fin M, ε < (j:ℝ)/M-rankCDF s j.val

theorem negative_first_sum {M k : ℕ} (ε : ℝ) (p : (Fin k → Fin M) → ℝ) :
    finiteEventMass p (negativeRankCrossing ε) = ∑ j : Fin M, finiteEventMass p (rankFirst ε j) := by
  classical
  unfold finiteEventMass
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  by_cases hb : negativeRankCrossing ε s
  · obtain ⟨a,ha⟩ := hb
    let E (j : ℕ) := j<M ∧ ε < (j:ℝ)/M-rankCDF s j
    have hn : ∃ j, E j := ⟨a,a.isLt,ha⟩
    let j : Fin M := ⟨Nat.find hn,(Nat.find_spec hn).1⟩
    have hj : rankFirst ε j s := ⟨(Nat.find_spec hn).2,fun l hl => by
      by_contra! h
      have hh := Nat.find_min' hn (show E l from ⟨hl.trans j.isLt,h⟩)
      exact (not_le_of_gt hl) hh⟩
    have he (i : Fin M) : rankFirst ε i s ↔ i=j := by
      constructor
      · intro hi
        apply le_antisymm
        · by_contra! h
          exact (not_le_of_gt hj.1) (hi.2 _ h)
        · by_contra! h
          exact (not_le_of_gt hi.1) (hj.2 _ h)
      · rintro rfl; exact hj
    simp [show negativeRankCrossing ε s from ⟨a,ha⟩,he]
  · have hf (i : Fin M) : ¬rankFirst ε i s := fun h => hb ⟨i,h.1⟩
    simp [hb,hf]

end
end SmoothEntropyRelease
