import Saf.OrderPolynomial

open scoped BigOperators
open Polynomial

namespace Saf.OrderPolynomial

/-- Prescribed strict steps shift a weak chain by the number of
prescribed steps already traversed. -/
def stepCount (S : Finset ℕ) (i : ℕ) : ℕ := (S.filter (· < i)).card

theorem stepCount_succ (S : Finset ℕ) (i : ℕ) :
    stepCount S (i+1) = stepCount S i + if i ∈ S then 1 else 0 := by
  classical
  have he : S.filter (· < (i+1)) =
      if i ∈ S then insert i (S.filter (· < i)) else S.filter (· < i) := by
    ext j
    by_cases hi : i ∈ S <;> simp [hi] <;> omega
  by_cases hi : i ∈ S
  · have hn : i ∉ S.filter (· < i) := by simp
    simp [stepCount,he,hi,Finset.card_insert_of_notMem hn]
  · simp [stepCount,he,hi]

theorem stepCount_mono (S : Finset ℕ) : Monotone (stepCount S) := by
  intro i j hij
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hS,hi⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hS,hi.trans_le hij⟩

theorem stepCount_last (S : Finset ℕ) (n : ℕ) (hS : S ⊆ Finset.range n) :
    stepCount S n = S.card := by
  unfold stepCount
  congr 1
  apply Finset.filter_true_of_mem
  exact fun i hi => Finset.mem_range.mp (hS hi)

def ChainSteps (n q : ℕ) (S : Finset ℕ) :=
  {x : Fin (n+1) → Fin q //
    ∀ i : Fin n, (x i.castSucc).val + (if i.val ∈ S then 1 else 0) ≤ (x i.succ).val}

private theorem accumulate_steps {n q : ℕ} {S : Finset ℕ} (x : ChainSteps n q S)
    {i j : Fin (n+1)} (hij : i ≤ j) :
    (x.val i).val + stepCount S j.val ≤ (x.val j).val + stepCount S i.val := by
  induction hj : j.val using Nat.strong_induction_on generalizing j with
  | h b ih =>
    by_cases he : i = j
    · subst j
      exact le_rfl
    · have hl : i.val < j.val := lt_of_le_of_ne hij he
      let k : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
      have hkj : k.succ = j := Fin.ext (by change j.val-1+1=j.val; omega)
      have hk : i ≤ k.castSucc := by change i.val ≤ j.val-1; omega
      have hrec := ih k.val (by change j.val-1 < b; omega) k.castSucc hk rfl
      have hs := x.property k
      have hcount := stepCount_succ S k.val
      have hcount' : stepCount S j.val =
          stepCount S k.val + if k.val ∈ S then 1 else 0 := by
        simpa only [← hkj] using hcount
      rw [hkj] at hs
      change (x.val i).val + stepCount S k.val ≤ _ at hrec
      omega

private theorem chain_shift_bound {n q : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range n) (x : ChainSteps n q S) (i : Fin (n+1)) :
    stepCount S i.val ≤ (x.val i).val ∧
      (x.val i).val - stepCount S i.val < q-S.card := by
  have hz : stepCount S 0 = 0 := by simp [stepCount]
  have ha := accumulate_steps x (i := 0) (j := i) (Fin.zero_le i)
  change (x.val 0).val + stepCount S i.val ≤ (x.val i).val + stepCount S 0 at ha
  rw [hz,add_zero] at ha
  have hb := accumulate_steps x (i := i) (j := Fin.last n) (Fin.le_last i)
  change (x.val i).val + stepCount S n ≤ (x.val (Fin.last n)).val+stepCount S i.val at hb
  rw [stepCount_last S n hS] at hb
  have hc := (x.val (Fin.last n)).isLt
  omega

/-- Subtract one from all subsequent levels at each prescribed strict
position, giving a bijection with weak chains in the remaining rows. -/
noncomputable def stepShift {n q : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.range n) :
    ChainSteps n q S ≃ (Fin (n+1) →o Fin (q-S.card)) where
  toFun x :=
    { toFun := fun i =>
        ⟨(x.val i).val-stepCount S i.val,(chain_shift_bound hS x i).2⟩
      monotone' := by
        intro i j hij
        have hk := accumulate_steps x hij
        have hi := (chain_shift_bound hS x i).1
        change (x.val i).val-stepCount S i.val ≤ (x.val j).val-stepCount S j.val
        omega }
  invFun y :=
    ⟨fun i => ⟨(y i).val+stepCount S i.val,by
      have h₁ := (y i).isLt
      have h₂ := stepCount_mono S (Fin.le_last i : i ≤ Fin.last n)
      change stepCount S i.val ≤ stepCount S n at h₂
      rw [stepCount_last S n hS] at h₂
      omega⟩,by
      intro i
      have hy := y.monotone (show i.castSucc ≤ i.succ from Nat.le_succ i.val)
      change (y i.castSucc).val ≤ (y i.succ).val at hy
      have hs := stepCount_succ S i.val
      change (y i.castSucc).val+stepCount S i.val+(if i.val ∈ S then 1 else 0) ≤
        (y i.succ).val+stepCount S (i.val+1)
      omega⟩
  left_inv x := Subtype.ext (funext (fun i => Fin.ext (by
    change (x.val i).val-stepCount S i.val+stepCount S i.val = (x.val i).val
    exact Nat.sub_add_cancel (chain_shift_bound hS x i).1)))
  right_inv y := by
    apply DFunLike.ext
    intro i
    apply Fin.ext
    exact Nat.add_sub_cancel _ _

/-- A weak chain with m entries in q rows is a choice of m distinct
rows in q+m−1 rows, after adding its index to each entry. -/
noncomputable def chainToSubset (n q : ℕ) :
    (Fin (n+1) →o Fin q) ≃ (Fin (n+1) ↪o Fin (q+n)) where
  toFun f := OrderEmbedding.ofStrictMono (fun i =>
    ⟨(f i).val+i.val,by have := (f i).isLt; have := i.isLt; omega⟩)
    (fun i j hij => by
      have h := f.monotone hij.le
      change (f i).val ≤ (f j).val at h
      change (f i).val+i.val < (f j).val+j.val
      exact Nat.add_lt_add_of_le_of_lt h hij)
  invFun f :=
    { toFun := fun i => ⟨(f i).val-i.val,by
        have bound (i j : Fin (n+1)) (h : i ≤ j) :
            (f i).val+j.val ≤ (f j).val+i.val := by
          induction hj : j.val using Nat.strong_induction_on generalizing j with
          | h k ih =>
            by_cases he : i = j
            · subst j
              exact le_rfl
            · have hlt : i.val < j.val := lt_of_le_of_ne h he
              let p : Fin (n+1) := ⟨j.val-1,by have := j.isLt; omega⟩
              have hp : p < j := by change j.val-1 < j.val; omega
              have hip : i ≤ p := by change i.val ≤ j.val-1; omega
              have hrec := ih p.val (by change j.val-1 < k; omega) p hip rfl
              have hf : (f p).val < (f j).val := f.strictMono hp
              change (f i).val+(j.val-1) ≤ (f p).val+i.val at hrec
              omega
        have hi := bound i (Fin.last n) (Fin.le_last i)
        have hj := (f (Fin.last n)).isLt
        have h₀ := bound 0 i (Fin.zero_le i)
        change (f 0).val+i.val ≤ (f i).val+0 at h₀
        change (f i).val+n ≤ (f (Fin.last n)).val+i.val at hi
        omega⟩
      monotone' := by
        intro i j hij
        change (f i).val-i.val ≤ (f j).val-j.val
        induction hj : j.val using Nat.strong_induction_on generalizing j with
        | h k ih =>
          by_cases he : i = j
          · subst j
            exact le_rfl
          · have hlt : i.val < j.val := lt_of_le_of_ne hij he
            let p : Fin (n+1) := ⟨j.val-1,by have := j.isLt; omega⟩
            have hp : p < j := by change j.val-1 < j.val; omega
            have hip : i ≤ p := by change i.val ≤ j.val-1; omega
            have hrec := ih p.val (by change j.val-1 < k; omega) p hip rfl
            have hf : (f p).val < (f j).val := f.strictMono hp
            change (f i).val-i.val ≤ (f p).val-(j.val-1) at hrec
            omega }
  left_inv f := by
    apply DFunLike.ext
    intro i
    apply Fin.ext
    exact Nat.add_sub_cancel _ _
  right_inv f := by
    apply DFunLike.ext
    intro i
    apply Fin.ext
    change (f i).val-i.val+i.val = (f i).val
    apply Nat.sub_add_cancel
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | h k ih =>
      by_cases hz : k = 0
      · omega
      · let j : Fin (n+1) := ⟨k-1,by have := i.isLt; omega⟩
        have hj : j < i := by change k-1 < i.val; omega
        have h₁ := ih j.val (by change k-1 < k; omega) j rfl
        have h₂ : (f j).val < (f i).val := f.strictMono hj
        change k-1 ≤ (f j).val at h₁
        omega

/-- The falling-factorial reflection used by reciprocity. The chosen
shift is the number of available weak steps on the opposite side. -/
theorem binomial_reflection (n : ℕ) (x : ℚ) :
    (binomial n).eval (-x) = (-1 : ℚ)^n * (binomial n).eval (x+n-1) := by
  have hprod : ∀ m : ℕ, ∀ a : ℚ,
      (∏ j ∈ Finset.range m, (a+(j:ℚ))) =
        ∏ j ∈ Finset.range m, (a+m-1-(j:ℚ)) := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ m ih =>
      intro a
      rw [Finset.prod_range_succ,Finset.prod_range_succ',ih a]
      push_cast
      rw [mul_comm]
      congr 1
      · ring
      · exact Finset.prod_congr rfl (fun i _ => by push_cast; ring)
  simp only [binomial,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  have he : (∏ j ∈ Finset.range n, (-x-(j:ℚ))) =
      (-1:ℚ)^n * ∏ j ∈ Finset.range n, (x+(j:ℚ)) := by
    calc
      _ = ∏ j ∈ Finset.range n, (-1:ℚ)*(x+(j:ℚ)) :=
        Finset.prod_congr rfl (fun j _ => by ring)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  rw [he,hprod]
  ring

end Saf.OrderPolynomial
