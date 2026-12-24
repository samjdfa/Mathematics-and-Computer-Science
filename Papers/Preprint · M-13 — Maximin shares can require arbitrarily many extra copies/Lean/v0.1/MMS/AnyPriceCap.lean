import MMS.FractionalAnyPrice
import Mathlib.Data.Fintype.Sum

open scoped BigOperators

namespace MMS.Paper

/-- Universal feasibility of a cap, in the exact strict total-budget
form. The input list supplies the order of agents in the resulting
allocation. -/
def SafeCap (δ κ : ℝ) : Prop :=
  0 ≤ κ ∧ κ ≤ 1 ∧
    ∀ (A : Type) [Fintype A], ∀ (agents : List A), agents.Nodup → (∀ a, a ∈ agents) →
      ∀ (m : ℕ), 0 < m → ∀ (v : A → Utility) (b s : A → ℝ),
      (∀ a g, g < m → 0 ≤ v a g) →
      (∀ a, 0 < b a ∧ b a ≤ κ) → (∑ a, b a) < 1-δ →
      (∀ a, IsAnyPrice m (v a) (b a) (s a)) →
      ∃ give : A → Bundle, validAllocation m (agents.map give) = true ∧
        (flatten (agents.map give)).Nodup ∧ ∀ a, s a ≤ (total (v a) (give a) : ℝ)

noncomputable def cStar (δ : ℝ) : ℝ := sSup {κ : ℝ | SafeCap δ κ}

private theorem cap_zero (δ : ℝ) : SafeCap δ 0 := by
  refine ⟨le_rfl,by norm_num,?_⟩
  intro A _ agents hn hall m hm v b s hv hb ht hs
  have no (a : A) : False := (not_lt_of_ge (hb a).2) (hb a).1
  have he : agents = [] := by cases agents with
    | nil => rfl
    | cons a as => exact (no a).elim
  refine ⟨fun _ => [],?_,?_,fun a => (no a).elim⟩
  · simp [he,validAllocation]
  · simp [he,flatten]

/-- The equal-budget ordinal example rules out every cap at least
its single-agent budget, with the strict total-budget inequality. -/
theorem counterexample_bounds_cap (δ ε : ℝ) (he : 0 < ε) (n h : ℕ) (hn : 2 ≤ n)
    (hlog : 6 ≤ logStar (n+h)) (hsmall : 1332*h < logStar (n+h)-3)
    (hbudget : (n:ℝ)/((n+h:ℕ):ℝ) < 1-δ) :
    cStar δ ≤ 1/((n+h:ℕ):ℝ) := by
  classical
  obtain ⟨v,w,hv,hw,hav,haw,hno⟩ := ordinal_anyPrice ε he n h hn hlog hsmall
  apply csSup_le ⟨0,cap_zero δ⟩
  intro κ hκ
  by_contra H
  have hκ' : 1/((n+h:ℕ):ℝ) ≤ κ := (lt_of_not_ge H).le
  let A := Fin (n/2) ⊕ Fin (n-n/2)
  letI : Fintype A := inferInstanceAs (Fintype (Fin (n/2) ⊕ Fin (n-n/2)))
  let left : List A := List.ofFn Sum.inl
  let right : List A := List.ofFn Sum.inr
  let agents := left++right
  have hleft : left.Nodup := List.nodup_ofFn.mpr Sum.inl_injective
  have hright : right.Nodup := List.nodup_ofFn.mpr Sum.inr_injective
  have hdis : left.Disjoint right := by
    intro a ha hb
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hb
    have := hi.trans hj.symm
    contradiction
  have hall : ∀ a : A, a ∈ agents := by
    intro a
    cases a with
    | inl i => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    | inr i => exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let values : A → Utility := Sum.elim (fun _ => v) (fun _ => w)
  let budget : A → ℝ := fun _ => 1/((n+h:ℕ):ℝ)
  have hpos : 0 < 1/((n+h:ℕ):ℝ) := by positivity
  have htotal : (∑ a : A, budget a) < 1-δ := by
    have hc : Fintype.card A = n := by simp [A]; omega
    simpa [budget,hc,mul_one_div] using hbudget
  obtain ⟨give,hvalid,hnd,hmet⟩ := hκ.2.2 A agents
    (List.nodup_append.mpr ⟨hleft,hright,hdis⟩) hall (3*(n+h)) (by omega)
    values budget (fun _ => 1)
    (fun a g hg => by cases a; exact (hv.1 g hg).1.le; exact (hw.1 g hg).1.le)
    (fun _ => ⟨hpos,hκ'⟩) htotal (fun a => by cases a; exact hav; exact haw)
  let p := left.map give
  let q := right.map give
  have heq : agents.map give = p ++ q := List.map_append
  apply hno
  refine ⟨p,q,by simp [p,left],by simp [q,right],?_,?_,?_,?_⟩
  · rw [← heq]; exact hvalid
  · rw [← heq]; exact hnd
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have hh := hmet (Sum.inl i)
    exact_mod_cast hh
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have hh := hmet (Sum.inr i)
    exact_mod_cast hh

/-- Proposition 5 with an explicit cutoff on the iterated logarithm
and an explicit constant in the O-bound. -/
theorem anyPrice_cap_upper (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hbig : 4004 ≤ logStar ⌈1/δ⌉₊) :
    cStar δ ≤ 2664*δ/(logStar ⌈1/δ⌉₊ : ℝ) := by
  obtain ⟨n,h,hn,hlog,hsmall,hbudget,hcap⟩ := anyPrice_gap_parameters δ hδ hδ' hbig
  exact (counterexample_bounds_cap δ 1 (by norm_num) n h hn hlog hsmall hbudget).trans hcap

end MMS.Paper
