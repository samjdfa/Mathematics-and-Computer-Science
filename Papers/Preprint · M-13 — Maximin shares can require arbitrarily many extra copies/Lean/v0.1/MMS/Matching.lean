import MMS.Certificate
namespace MMS
open List
open scoped Classical
noncomputable section
variable {α β γ : Type}

def tot (xs : List α) (f : α → ℤ) : ℤ := (xs.map f).sum

@[simp] theorem tot_nil (f : α → ℤ) : tot [] f = 0 := rfl
@[simp] theorem tot_cons (x : α) (xs : List α) (f : α → ℤ) :
    tot (x::xs) f = f x + tot xs f := by simp [tot]
@[simp] theorem tot_append (xs ys : List α) (f : α → ℤ) :
    tot (xs++ys) f = tot xs f + tot ys f := by simp [tot]
@[simp] theorem tot_map (xs : List α) (g : α → β) (f : β → ℤ) :
    tot (xs.map g) f = tot xs (fun x => f (g x)) := by simp [tot,Function.comp_def]
@[simp] theorem tot_flat (xs : List α) (g : α → List β) (f : β → ℤ) :
    tot (xs.flatMap g) f = tot xs (fun x => tot (g x) f) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]
@[simp] theorem tot_const (xs : List α) (c : ℤ) :
    tot xs (fun _ => c) = (xs.length:ℤ)*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [tot_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one]; ring
@[simp] theorem tot_repeat (n : ℕ) (x : α) (f : α → ℤ) :
    tot (replicate n x) f = (n:ℤ)*f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [replicate_succ,tot_cons,ih,Nat.cast_succ]; ring
theorem tadd (xs : List α) (f g : α → ℤ) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := sum_map_add
theorem tsub (xs : List α) (f g : α → ℤ) :
    tot xs (fun x => f x - g x) = tot xs f - tot xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [tot_cons,tot_cons,tot_cons,ih]; ring
theorem tmul (xs : List α) (c : ℤ) (g : α → ℤ) :
    tot xs (fun x => c * g x) = c * tot xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [tot_cons,tot_cons,ih]; ring
theorem tcongr {xs : List α} {f g : α → ℤ} (h : ∀ x ∈ xs, f x = g x) :
    tot xs f = tot xs g := congrArg List.sum (List.map_congr_left h)
theorem tle {xs : List α} {f g : α → ℤ} (h : ∀ x ∈ xs, f x ≤ g x) :
    tot xs f ≤ tot xs g := List.sum_le_sum h
theorem tperm {xs ys : List α} (h : xs.Perm ys) (f : α → ℤ) :
    tot xs f = tot ys f := (h.map f).sum_eq

theorem count_tot [DecidableEq α] (xs : List α) (a : α) :
    tot xs (fun b => if b = a then 1 else 0) = (xs.count a:ℤ) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    rw [tot_cons,ih,count_cons]
    by_cases h : b = a <;> simp [h]
    omega

theorem same_supply {xs ys : List α} (h : ∀ f, tot xs f = tot ys f) :
    xs.Perm ys := by
  rw [perm_iff_count]
  intro a
  have e := h (fun b => if b = a then 1 else 0)
  rw [count_tot,count_tot] at e
  omega

theorem map_lift (f : α → β) (l : List α) (t : List β)
    (h : (l.map f).Perm t) : ∃ u : List α, u.Perm l ∧ u.map f = t := by
  induction t generalizing l with
  | nil =>
    have hl := h.length_eq
    simp at hl
    subst l
    exact ⟨[],by simp⟩
  | cons y ys ih =>
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (h.mem_iff.mpr (by simp : y ∈ y::ys))
    obtain ⟨p,q,rfl⟩ := mem_iff_append.mp hx
    have hperm : (p ++ x :: q).Perm (x :: (p++q)) := perm_middle
    have hrest := ((hperm.map f).symm.trans h).cons_inv
    obtain ⟨u,hu,he⟩ := ih _ hrest
    exact ⟨x::u,(Perm.cons x hu).trans hperm.symm,by simp [he]⟩

def below (u v : ℕ) : ℤ := if v ≤ u then 1 else 0

theorem sorted_match (A B : List α) (b r : α → ℕ)
    (sa : A.Pairwise (fun x y => b x ≤ b y))
    (sb : B.Pairwise (fun x y => r x ≤ r y))
    (hl : A.length = B.length)
    (h : ∀ u, tot A (fun x => below u (b x)) ≤ tot B (fun x => below u (r x))) :
    ∃ m : List (α × α), m.map Prod.fst = A ∧ m.map Prod.snd = B ∧
      ∀ x ∈ m, r x.2 ≤ b x.1 := by
  induction A generalizing B with
  | nil =>
    simp at hl
    have hnil := List.eq_nil_of_length_eq_zero hl.symm
    subst B
    exact ⟨[],by simp⟩
  | cons a A ih =>
    cases B with
    | nil => simp at hl
    | cons c B =>
      obtain ⟨ha,sa⟩ := List.pairwise_cons.mp sa
      obtain ⟨hc,sb⟩ := List.pairwise_cons.mp sb
      have hle : r c ≤ b a := by
        apply le_of_not_gt
        intro hbad
        have h0 : tot B (fun x => below (b a) (r x)) = tot B (fun _ => 0) :=
          tcongr fun x hx => by have := hc x hx; simp [below,show ¬r x ≤ b a by omega]
        have h1 : tot A (fun _ => 0) ≤ tot A (fun x => below (b a) (b x)) :=
          tle fun x _ => by unfold below; split <;> decide
        have h2 := h (b a)
        rw [tot_cons,tot_cons,h0,tot_const,mul_zero] at h2
        rw [tot_const,mul_zero] at h1
        have h3 : below (b a) (r c) = 0 := if_neg (not_le.mpr hbad)
        have h4 : below (b a) (b a) = 1 := if_pos le_rfl
        omega
      have ht : ∀ u, tot A (fun x => below u (b x)) ≤ tot B (fun x => below u (r x)) := by
        intro u
        by_cases he : b a ≤ u
        · have hh := h u
          rw [tot_cons,tot_cons] at hh
          have hb' : below u (b a) = 1 := if_pos he
          have hr' : below u (r c) = 1 := if_pos (hle.trans he)
          omega
        · have h0 : tot A (fun x => below u (b x)) = tot A (fun _ => 0) :=
            tcongr fun x hx => by have := ha x hx; simp [below,show ¬b x ≤ u by omega]
          have h1 : tot B (fun _ => 0) ≤ tot B (fun x => below u (r x)) :=
            tle fun x _ => by unfold below; split <;> decide
          simpa [h0] using h1
      obtain ⟨m,hf,hs,hm⟩ := ih B sa sb (by simpa using hl) ht
      exact ⟨(a,c)::m, by simp [hf], by simp [hs],
        List.forall_mem_cons.mpr ⟨hle,hm⟩⟩

def orderByNat (l : List α) (f : α → ℕ) :=
  l.mergeSort (fun x y => decide (f x ≤ f y))
theorem sort_ok (l : List α) (f : α → ℕ) :
    (orderByNat l f).Perm l ∧ (orderByNat l f).Pairwise (fun x y => f x ≤ f y) := by
  let rel := fun x y => decide (f x ≤ f y)
  have hs : (orderByNat l f).Pairwise (fun x y => rel x y = true) :=
    List.sorted_mergeSort (le := rel) (by simp [rel]; intros; omega)
      (by simp [rel]; intros; omega) l
  exact ⟨mergeSort_perm _ _,hs.imp (by simp [rel])⟩

/-- Sorted comparison, including ties. -/
theorem match_lists (l : List α) (b r : α → ℕ)
    (h : ∀ u, tot l (fun x => below u (b x)) ≤ tot l (fun x => below u (r x))) :
    ∃ m : List (α × α), (m.map Prod.fst).Perm l ∧ (m.map Prod.snd).Perm l ∧
      ∀ x ∈ m, r x.2 ≤ b x.1 := by
  obtain ⟨pa,sa⟩ := sort_ok l b
  obtain ⟨pb,sb⟩ := sort_ok l r
  obtain ⟨m,hf,hs,hm⟩ := sorted_match _ _ b r sa sb (pa.length_eq.trans pb.length_eq.symm)
    (fun u => by rw [tperm pa,tperm pb]; exact h u)
  exact ⟨m, hf.symm ▸ pa, hs.symm ▸ pb, hm⟩

/-- Put two assignments on the same ordered list of upper bounds. -/
theorem match_two (l : List α) (b r s : α → ℕ)
    (h : ∀ u, tot l (fun x => below u (b x)) ≤ tot l (fun x => below u (r x)))
    (h' : ∀ u, tot l (fun x => below u (b x)) ≤ tot l (fun x => below u (s x))) :
    ∃ m : List (α × α × α), (m.map Prod.fst).Perm l ∧
      (m.map (fun x => x.2.1)).Perm l ∧ (m.map (fun x => x.2.2)).Perm l ∧
      ∀ x ∈ m, r x.2.1 ≤ b x.1 ∧ s x.2.2 ≤ b x.1 := by
  obtain ⟨pa,sa⟩ := sort_ok l b
  obtain ⟨pb,sb⟩ := sort_ok l r
  obtain ⟨pc,sc⟩ := sort_ok l s
  obtain ⟨m,hf,hs,hm⟩ := sorted_match _ _ b r sa sb (pa.length_eq.trans pb.length_eq.symm)
    (fun u => by rw [tperm pa,tperm pb]; exact h u)
  obtain ⟨m',hf',hs',hm'⟩ := sorted_match _ _ b s sa sc (pa.length_eq.trans pc.length_eq.symm)
    (fun u => by rw [tperm pa,tperm pc]; exact h' u)
  have aux : ∀ (u v : List (α × α)), u.map Prod.fst = v.map Prod.fst →
      (∀ x ∈ u, r x.2 ≤ b x.1) → (∀ x ∈ v, s x.2 ≤ b x.1) →
      ∃ w : List (α × α × α), w.map Prod.fst = u.map Prod.fst ∧
      w.map (fun x => x.2.1) = u.map Prod.snd ∧ w.map (fun x => x.2.2) = v.map Prod.snd ∧
      ∀ x ∈ w, r x.2.1 ≤ b x.1 ∧ s x.2.2 ≤ b x.1 := by
    intro u
    induction u with
    | nil =>
      intro v he _ _
      simp at he
      subst v
      exact ⟨[],by simp⟩
    | cons x u ih =>
      rintro (_|⟨⟨y,z⟩,v⟩) he h1 h2
      · simp at he
      simp only [map_cons,cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨w,hw,hx,hy,hz⟩ := ih v he (List.forall_mem_cons.mp h1).2 (List.forall_mem_cons.mp h2).2
      exact ⟨(x.1,x.2,z)::w,by simp [hw],by simp [hx],by simp [hy],
        List.forall_mem_cons.mpr ⟨⟨(List.forall_mem_cons.mp h1).1,(List.forall_mem_cons.mp h2).1⟩,hz⟩⟩
  obtain ⟨w,hw,hx,hy,hz⟩ := aux m m' (hf.trans hf'.symm) hm hm'
  exact ⟨w,by rw [hw,hf]; exact pa,by rw [hx,hs]; exact pb,by rw [hy,hs']; exact pc,hz⟩

end
end MMS
