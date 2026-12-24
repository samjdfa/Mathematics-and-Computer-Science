import PmrLogGap.SweepForwardRestriction
import PmrLogGap.SignatureWeights

open scoped BigOperators

namespace PmrLogGap.Signatures

variable {X S : Type*}

def nearlinearAccuracy (n g : ℕ) : ℕ := (2*n+g-1)/g

theorem nearlinear_accuracy_bounds (n g : ℕ) (hn : 0<n) (hg : 0<g) :
    1≤nearlinearAccuracy n g ∧ nearlinearAccuracy n g≤4*n ∧
      (n:ℚ)/nearlinearAccuracy n g≤(g:ℚ)/2 := by
  let r := nearlinearAccuracy n g
  have he : 2*n+g-1=(2*n-1)+g := by omega
  have hR : r=(2*n-1)/g+1 := by
    rw [nearlinearAccuracy,he,Nat.add_div_right _ hg]
  have hr : 0<r := by omega
  have hh : 2*n≤r*g := by
    have hmod := Nat.mod_lt (2*n-1) hg
    have hdiv := Nat.mod_add_div (2*n-1) g
    rw [hR,Nat.add_mul,one_mul]
    nlinarith
  have hUpper : r≤2*n := by
    have h := Nat.div_le_self (2*n-1) g
    omega
  refine ⟨hr,hUpper.trans (by omega),?_⟩
  have hr' : (0:ℚ)<r := by exact_mod_cast hr
  have hh' : (2:ℚ)*n≤(r:ℚ)*g := by exact_mod_cast hh
  exact (div_le_div_iff₀ hr' (by norm_num : (0:ℚ)<2)).mpr (by nlinarith)

/-- Independent per-part estimates give exactly the additive
allowance `n/r` on a signature transition. The crossing cost
is counted once and the residual orientation is independent
in each part. -/
theorem nearlinear_part_budget {C : Type*} [Fintype C]
    (cross n r : ℕ) (vertices exact estimated : C → ℕ) (hr : 0<r)
    (hSizes : (∑ i,vertices i)≤n)
    (hLocal : ∀ i, exact i≤estimated i ∧ (estimated i:ℚ)≤(exact i:ℚ)+(vertices i:ℚ)/r) :
    cross+∑ i,exact i≤cross+∑ i,estimated i ∧
      ((cross+∑ i,estimated i:ℕ):ℚ)≤((cross+∑ i,exact i:ℕ):ℚ)+(n:ℚ)/r := by
  classical
  refine ⟨Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => (hLocal i).1)) _,?_⟩
  have hR : (0:ℚ)<r := by exact_mod_cast hr
  have hSum : (∑ i,(vertices i:ℚ))≤n := by exact_mod_cast hSizes
  push_cast
  calc
    _ ≤ (cross:ℚ)+∑ i,((exact i:ℚ)+(vertices i:ℚ)/r) :=
      add_le_add_left (Finset.sum_le_sum (fun i _ => (hLocal i).2)) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_div,add_assoc]
      exact add_le_add_left (div_le_div_of_nonneg_right hSum hR.le) _

def StrictEstimatedEdge (w : S → S → ℕ) (b : ℕ) (p q : S) : Prop :=
  w p q<b

/-- Thresholding strictly below b gives the exact pair decision
on the promise. The forward route may project even when its
cap is below the within-signature guarantee. -/
theorem nearlinear_promise_pair (sig : X → S) (dist : X → X → ℕ) (flip : X → X → ℕ → Prop)
    (n a b h : ℕ) (hn : 0<n) (hab : a<b) (hCap : h≤b-1) (w : S → S → ℕ)
    (hFlip : ∀ x y k, flip x y k → dist x y≤k)
    (hDirect : ∀ x y, Cap flip (dist x y) x y)
    (hInside : ∀ x y, sig x=sig y → Cap flip h x y)
    (hWitness : ∀ p q, w p q<b → ∃ x y, sig x=p ∧ sig y=q ∧ dist x y≤w p q)
    (hEst : ∀ x y, (w (sig x) (sig y):ℚ) ≤ (dist x y:ℚ)+(n:ℚ)/nearlinearAccuracy n (b-a))
    (x y : X) :
    (Cap flip a x y → Relation.ReflTransGen (StrictEstimatedEdge w b) (sig x) (sig y)) ∧
    (Relation.ReflTransGen (StrictEstimatedEdge w b) (sig x) (sig y) → Cap flip (b-1) x y) := by
  have hGap : 0<b-a := by omega
  have hr := (nearlinear_accuracy_bounds n (b-a) hn hGap).2.2
  have hBA : ((b-a:ℕ):ℚ)=(b:ℚ)-a := Nat.cast_sub hab.le
  constructor
  · intro hRoute
    induction hRoute with
    | refl => exact .refl
    | @tail p q _ hNext ih =>
      obtain ⟨k,hk,hf⟩ := hNext
      have hDb := (hFlip p q k hf).trans hk
      have hDb' : (dist p q:ℚ)≤a := by exact_mod_cast hDb
      have hEst' := hEst p q
      have hb' : (a:ℚ)<b := by exact_mod_cast hab
      have hLT : (w (sig p) (sig q):ℚ)<b := by rw [hBA] at hr; linarith
      exact ih.tail (by exact_mod_cast hLT)
  · intro hRoute
    apply (signature_quotient dist flip sig h (b-1) hFlip hDirect hInside).2 hCap x y
    induction hRoute with
    | refl => exact .refl
    | tail _ hEdge ih =>
      obtain ⟨u,v,hu,hv,huv⟩ := hWitness _ _ hEdge
      exact ih.tail ⟨u,v,hu,hv,huv.trans (by unfold StrictEstimatedEdge at hEdge; omega)⟩

/-- The same computed threshold graph gives the global decision.
Quantifying over original matchings is exactly quantifying over
the feasible signatures, represented by the range of sig. -/
theorem nearlinear_promise_global (sig : X → S) (dist : X → X → ℕ) (flip : X → X → ℕ → Prop)
    (n a b h : ℕ) (hn : 0<n) (hab : a<b) (hCap : h≤b-1) (w : S → S → ℕ)
    (hFlip : ∀ x y k, flip x y k → dist x y≤k)
    (hDirect : ∀ x y, Cap flip (dist x y) x y)
    (hInside : ∀ x y, sig x=sig y → Cap flip h x y)
    (hWitness : ∀ p q, w p q<b → ∃ x y, sig x=p ∧ sig y=q ∧ dist x y≤w p q)
    (hEst : ∀ x y, (w (sig x) (sig y):ℚ) ≤ (dist x y:ℚ)+(n:ℚ)/nearlinearAccuracy n (b-a)) :
    ((∀ x y, Cap flip a x y) →
      ∀ p∈Set.range sig, ∀ q∈Set.range sig, Relation.ReflTransGen (StrictEstimatedEdge w b) p q) ∧
    ((∀ p∈Set.range sig, ∀ q∈Set.range sig, Relation.ReflTransGen (StrictEstimatedEdge w b) p q) →
      ∀ x y, Cap flip (b-1) x y) := by
  have h := nearlinear_promise_pair sig dist flip n a b h hn hab hCap w hFlip hDirect hInside hWitness hEst
  constructor
  · rintro hAll p ⟨x,rfl⟩ q ⟨y,rfl⟩
    exact (h x y).1 (hAll x y)
  · intro hAll x y
    exact (h x y).2 (hAll _ ⟨x,rfl⟩ _ ⟨y,rfl⟩)

end PmrLogGap.Signatures
