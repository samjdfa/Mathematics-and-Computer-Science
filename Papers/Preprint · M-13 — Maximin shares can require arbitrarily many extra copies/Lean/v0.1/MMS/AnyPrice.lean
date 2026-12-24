import MMS.Ordinal

namespace MMS.Paper

def priceTotal (p : Good → ℝ) (b : Bundle) : ℝ := (b.map p).sum

structure Prices (m : ℕ) where
  price : Good → ℝ
  nonneg : ∀ g < m, 0 ≤ price g
  total_one : priceTotal price (List.range m) = 1

/-- The threshold form of the min-max AnyPrice share: every price
vector has an affordable valid bundle of at least this value. -/
def AnyPriceAtLeast (m : ℕ) (v : Utility) (budget share : ℝ) : Prop :=
  ∀ p : Prices m, ∃ b : Bundle, validBundle m b = true ∧
    priceTotal p.price b ≤ budget ∧ share ≤ (total v b : ℝ)

def IsAnyPrice (m : ℕ) (v : Utility) (budget share : ℝ) : Prop :=
  AnyPriceAtLeast m v budget share ∧
    ∀ x > share, ¬ AnyPriceAtLeast m v budget x

private theorem price_flatten (p : Good → ℝ) (a : Allocation) :
    priceTotal p (flatten a) = (a.map (priceTotal p)).sum := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    change priceTotal p (b ++ flatten a) = priceTotal p b + (a.map (priceTotal p)).sum
    rw [← ih]
    simp [priceTotal]

private theorem price_perm {p : Good → ℝ} {a b : Bundle} (h : a.Perm b) :
    priceTotal p a = priceTotal p b := (h.map p).sum_eq

private theorem lower_sum (p : Good → ℝ) (a : Allocation) (t : ℝ)
    (h : ∀ b ∈ a, t < priceTotal p b) :
    (a.length : ℝ)*t ≤ (a.map (priceTotal p)).sum ∧
      (0 < a.length → (a.length : ℝ)*t < (a.map (priceTotal p)).sum) := by
  induction a with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hle,_⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hb := h b (by simp)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    exact ⟨by linarith, fun _ => by linarith⟩

private theorem partition_bundle_valid {m r : ℕ} {a : Allocation} (ha : IsPartition r m a)
    {b : Bundle} (hb : b ∈ a) : validBundle m b = true := by
  have hall : (flatten a).Nodup := ha.2.nodup_iff.mpr List.nodup_range
  have hsub : List.Sublist b (flatten a) := by
    obtain ⟨xs,ys,rfl⟩ := List.mem_iff_append.mp hb
    rw [flat_app]
    change List.Sublist b (flatten xs ++ (b ++ flatten ys))
    exact (List.sublist_append_left b _).trans (List.sublist_append_right _ _)
  refine valid_of_nodup m b (hsub.nodup hall) ?_
  intro x hx
  exact List.mem_range.mp (ha.2.mem_iff.mp (hsub.subset hx))

/-- The 1-out-of-r share is affordable at all prices. -/
theorem partition_guarantees_anyPrice {m r : ℕ} (hr : 0 < r) {v : Utility} {s : ℝ}
    (a : Allocation) (ha : IsPartition r m a) (hv : ∀ b ∈ a, s ≤ (total v b : ℝ)) :
    AnyPriceAtLeast m v (1/(r:ℝ)) s := by
  intro p
  have hbudget : ∃ b ∈ a, priceTotal p.price b ≤ 1/(r:ℝ) := by
    by_contra H
    have hgt (b : Bundle) (hb : b ∈ a) : 1/(r:ℝ) < priceTotal p.price b :=
      lt_of_not_ge (fun h => H ⟨b,hb,h⟩)
    have hl := (lower_sum p.price a _ hgt).2 (by rwa [ha.1])
    rw [← price_flatten, price_perm ha.2, p.total_one, ha.1] at hl
    have hp : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [mul_one_div_cancel hp] at hl
    exact (lt_irrefl (1:ℝ)) hl
  obtain ⟨b,hb,hp⟩ := hbudget
  exact ⟨b,partition_bundle_valid ha hb,hp,hv b hb⟩

private theorem price_eq_value (v : Utility) (b : Bundle) :
    priceTotal (fun g => (v g : ℝ)) b = (total v b : ℝ) := by
  induction b with
  | nil => simp [priceTotal,total]
  | cons g b ih =>
    change (v g : ℝ) + priceTotal (fun g => (v g : ℝ)) b =
      (((v g) + total v b : ℚ) : ℝ)
    rw [ih,Rat.cast_add]

private theorem price_div (p : Good → ℝ) (b : Bundle) (d : ℝ) :
    priceTotal (fun g => p g/d) b = priceTotal p b/d := by
  induction b with
  | nil => simp [priceTotal]
  | cons g b ih =>
    change p g/d + priceTotal (fun g => p g/d) b = (p g + priceTotal p b)/d
    rw [ih,add_div]

/-- Proportional prices certify the upper bound for AnyPrice whenever
the agent's total value is positive. -/
theorem proportional_price_upper {m : ℕ} {v : Utility} (hv : ∀ g < m, 0 ≤ v g)
    (ht : 0 < total v (List.range m)) (b s : ℝ)
    (h : AnyPriceAtLeast m v b s) : s ≤ b * (total v (List.range m) : ℝ) := by
  let d : ℝ := (total v (List.range m) : ℝ)
  have hd : 0 < d := by
    change (0 : ℝ) < (total v (List.range m) : ℝ)
    exact_mod_cast ht
  let p : Prices m :=
    { price := fun g => (v g : ℝ)/d
      nonneg := fun g hg => div_nonneg (by exact_mod_cast hv g hg) hd.le
      total_one := by rw [price_div,price_eq_value]; exact div_self hd.ne' }
  obtain ⟨a,_,ha,hs⟩ := h p
  change priceTotal (fun g => (v g : ℝ)/d) a ≤ b at ha
  rw [price_div,price_eq_value,div_le_iff₀ hd] at ha
  exact hs.trans ha

theorem Profile.exact_anyPrice {r : ℕ} {v : Utility} {ε : ℝ}
    (hr : 0 < r) (h : Profile r ε v) :
    IsAnyPrice (3*r) v (1/(r:ℝ)) 1 := by
  obtain ⟨a,ha,hvalues⟩ := h.2.1
  have ht : (total v (List.range (3*r)) : ℝ) = r := by
    rw [← price_eq_value v, ← price_perm ha.2,price_flatten, ← show a.length = r from ha.1]
    have hmass (xs : Allocation) (hv : ∀ b ∈ xs, total v b = 1) :
        (xs.map (priceTotal (fun g => (v g : ℝ)))).sum = (xs.length : ℝ) := by
      induction xs with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons,List.sum_cons,price_eq_value,hv b (by simp),Rat.cast_one,
          ih (fun b hb => hv b (List.mem_cons_of_mem _ hb)),List.length_cons,Nat.cast_add,Nat.cast_one]
        ring
    exact hmass a (fun l hl => (hvalues l hl).2)
  refine ⟨partition_guarantees_anyPrice hr a ha (by intro l hl; simp [(hvalues l hl).2]), ?_⟩
  intro x hx hprice
  have hpos : 0 < total v (List.range (3*r)) := by
    have hreal : 0 < (total v (List.range (3*r)) : ℝ) := by rw [ht]; exact_mod_cast hr
    exact_mod_cast hreal
  have hx' := proportional_price_upper (fun g hg => ((h.1 g hg).1).le) hpos _ _ hprice
  rw [ht,one_div_mul_cancel (by exact_mod_cast hr.ne' : (r:ℝ) ≠ 0)] at hx'
  exact (not_lt_of_ge hx') hx

/-- Equal-budget APS obstruction at exactly the parameters of the
ordinal counterexample. The sum of the budgets is n/(n+h). -/
theorem ordinal_anyPrice (ε : ℝ) (he : 0 < ε) (n h : ℕ) (hn : 2 ≤ n)
    (hlog : 6 ≤ logStar (n+h)) (hsmall : 1332*h < logStar (n+h)-3) :
    ∃ v w : Utility, Profile (n+h) ε v ∧ Profile (n+h) ε w ∧
      IsAnyPrice (3*(n+h)) v (1/((n+h:ℕ):ℝ)) 1 ∧
      IsAnyPrice (3*(n+h)) w (1/((n+h:ℕ):ℝ)) 1 ∧
      ¬ ∃ p q : Allocation, p.length = n/2 ∧ q.length = n-n/2 ∧
        validAllocation (3*(n+h)) (p ++ q) = true ∧ (flatten (p ++ q)).Nodup ∧
        (∀ b ∈ p, 1 ≤ total v b) ∧ (∀ b ∈ q, 1 ≤ total w b) := by
  obtain ⟨v,w,hv,hw,hno⟩ := corollary_one ε he n h hn hlog hsmall
  exact ⟨v,w,hv,hw,hv.exact_anyPrice (by omega),hw.exact_anyPrice (by omega),hno⟩

end MMS.Paper
