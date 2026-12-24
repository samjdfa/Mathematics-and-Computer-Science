import MMS.Items
namespace MMS
open Trees List
open scoped Classical
noncomputable section
variable (A : Frame)

def Hit (A : Frame) (u : ℕ) (x : X) : D → Prop
  | .mid k => u < X.low A x ∧ X.low A x ≤ u + A.w k
  | _ => False

theorem priceZ (i s t : Bool) (u : ℕ) (hu : u < A.M) (r : Row)
    (x : X) (g : D) (hr : (Item.z t r).valid A) (hx : X.valid A x) (hg : D.valid A g)
    (ha : 0 ≤ (Item.z t r).score A i + (Item.x t x).score A i + (Item.boost g).score A i)
    (hn : t = s → ¬ Hit A u x g) :
    A.C - cap s i ≤ (Item.z t r).price A s u + (Item.x t x).price A s u +
      (Item.boost g).price A s u := by
  by_cases ht : t = s
  · subst t
    have hb := need_bound A s i r hr
    have hx' := price_nonneg A s u (.x s x) hx
    have hz := price_nonneg A s u _ hr
    have hc : 0 ≤ cap s i := by unfold cap; split <;> decide
    have hd := price_nonneg A s u (.boost g) hg
    have hf := A.cap_min
    have hm := A.mpos
    simp only [Item.price,zp,xp,decide_eq_true_eq,decide_true,↓reduceIte] at hx' hz hd ⊢
    by_cases hbest : g = .best
    · rw [if_pos hbest]; omega
    have hred : D.val A g ≤ A.M := by
      cases g with
      | mid k => exact A.wle k
      | zero => exact Nat.zero_le _
      | best => contradiction
    have hreq : X.r A (decide (s=i)) x ≤ Slot.bound A r.1 + D.val A g := by
      simp only [Item.score] at ha hb
      omega
    by_cases hsmall : Slot.bound A r.1 ≤ u
    · have hlo : X.low A x ≤ u := by
        cases x with
        | small v =>
          have hno := hn rfl
          simp only [X.r] at hreq
          cases g with
          | best => contradiction
          | zero => simp only [D.val] at hreq; simp only [X.low]; omega
          | mid k =>
            simp only [Hit,X.low,D.val] at hno hreq ⊢
            omega
        | large => simp only [X.r] at hreq; omega
        | ix j p => have := A.base_min j; simp only [X.r] at hreq; omega
      rw [if_pos hlo] at hx' ⊢
      omega
    · rw [if_neg hsmall] at hz ⊢
      omega
  · exact priceZ_other A i s t u ht r x g hr hx hg ha

theorem priceY (i s t : Bool) (u j : ℕ) (x : X) (p : Bool)
    (hj : j < A.R) (hx : X.valid A x)
    (ha : 0 ≤ (Item.y t j).score A i + (Item.x t x).score A i + (Item.p t p).score A i) :
    A.C - cap s i ≤ (Item.y t j).price A s u + (Item.x t x).price A s u +
      (Item.p t p).price A s u := by
  have hx' := price_nonneg A s u (.x t x) hx
  have hp := price_nonneg A s u (.p t p) trivial
  have hc : 0 ≤ cap s i := by unfold cap; split <;> decide
  by_cases he : t = s
  · simp only [Item.price,if_pos he] at hx' hp ⊢
    omega
  simp only [Item.price,xp,decide_eq_false he,Bool.false_eq_true,if_neg he,↓reduceIte] at hx' hp ⊢
  have hm := A.mpos
  have htop := A.base_top hj
  have hreq : X.r A (decide (t=i)) x ≤ A.base j + 4*A.M := by
    simp only [Item.score,pval] at ha
    split_ifs at ha <;> omega
  cases x with
  | small _ => simp only; omega
  | large => simp only [X.r] at hreq; omega
  | ix l pl =>
    have hle : l ≤ j := by
      apply le_of_not_gt
      intro h
      have := A.base_gap h
      simp only [X.r] at hreq
      omega
    simp only
    by_cases ht : l = j
    · subst l
      cases pl with
      | true => simp; omega
      | false =>
        have hpref : p = true ∧ t = i := by
          by_cases hti : t = i <;> cases p <;>
            simp [Item.score,pval,X.r,hti] at ha ⊢ <;> omega
        obtain ⟨rfl,rfl⟩ := hpref
        simp [cap,he,Ne.symm he]
        omega
    · split_ifs <;> omega

theorem priceW (i s : Bool) (u : ℕ) (p q : Bool)
    (ha : 0 ≤ Item.w.score A i + (Item.p true p).score A i + (Item.p false q).score A i) :
    A.C - cap s i ≤ Item.w.price A s u + (Item.p true p).price A s u +
      (Item.p false q).price A s u := by
  have := A.mpos
  cases s <;> cases i <;> cases p <;> cases q <;>
    simp [Item.price,Item.score,pval,cap] at ha ⊢ <;> omega

def forms (l : List ℤ) : Prop :=
  l.Perm [14,5,0] ∨ l.Perm [11,8,0] ∨ l.Perm [12,5,2] ∨
  l.Perm [10,8,1] ∨ l.Perm [16,2,1]

instance (l : List ℤ) : Decidable (forms l) := by unfold forms; infer_instance
def labs : List ℤ := [0,1,2,5,8,10,11,12,14,16]

set_option maxHeartbeats 2000000 in
theorem form_check :
    (labs.all fun a => labs.all fun b => labs.all fun c =>
       decide (a+b+c=19 → forms [a,b,c])) = true := by decide

theorem lab_mem (g : Item) : g.lab ∈ labs := by
  cases g <;> simp only [Item.lab] <;> (try split_ifs) <;> decide

def IDForm (l : List Item) : Prop :=
  (∃ s r x g, l.Perm [.z s r,.x s x,.boost g]) ∨
  (∃ s j x p, l.Perm [.y s j,.x s x,.p s p]) ∨
  (∃ p q, l.Perm [.w,.p true p,.p false q])

theorem lab_form (l : List Item) (hl : l.length = 3) (hw : tot l Item.lab = 19) :
    IDForm l := by
  have hh : forms (l.map Item.lab) := by
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
    have h1 := List.all_eq_true.mp form_check _ (lab_mem a)
    have h2 := List.all_eq_true.mp h1 _ (lab_mem b)
    have h3 := List.all_eq_true.mp h2 _ (lab_mem c)
    apply of_decide_eq_true h3
    simpa [add_assoc] using hw
  have view : ∀ a b c : ℤ, (l.map Item.lab).Perm [a,b,c] →
      ∃ x y z : Item, l.Perm [x,y,z] ∧ x.lab = a ∧ y.lab = b ∧ z.lab = c := by
    intro a b c h
    obtain ⟨p,hp,he⟩ := map_lift Item.lab l _ h
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (hp.length_eq.trans hl)
    simp only [map_cons,map_nil,cons.injEq,and_true] at he
    exact ⟨x,y,z,hp.symm,he⟩
  have h14 : ∀ x : Item, x.lab = 14 → ∃ y, x = .z true y := by
    intro x
    cases x with
    | z s _ | x s _ | y s _ | p s _ => cases s <;> simp [Item.lab]
    | w | boost _ => simp [Item.lab]
  have h11 : ∀ x : Item, x.lab = 11 → ∃ y, x = .z false y := by
    intro x
    cases x with
    | z s _ | x s _ | y s _ | p s _ => cases s <;> simp [Item.lab]
    | w | boost _ => simp [Item.lab]
  have h5 : ∀ x : Item, x.lab = 5 → ∃ y, x = .x true y := by
    intro x
    cases x with
    | z s _ | x s _ | y s _ | p s _ => cases s <;> simp [Item.lab]
    | w | boost _ => simp [Item.lab]
  have h8 : ∀ x : Item, x.lab = 8 → ∃ y, x = .x false y := by
    intro x
    cases x with
    | z s _ | x s _ | y s _ | p s _ => cases s <;> simp [Item.lab]
    | w | boost _ => simp [Item.lab]
  have h0 : ∀ x : Item, x.lab = 0 → ∃ y, x = .boost y := by
    intro x
    cases x with
    | z s _ | x s _ | y s _ | p s _ => cases s <;> simp [Item.lab]
    | w | boost _ => simp [Item.lab]
  have h12 : ∀ x : Item, x.lab = 12 → ∃ y, x = .y true y := by
    intro x
    cases x with
    | z s _ | x s _ | y s _ | p s _ => cases s <;> simp [Item.lab]
    | w | boost _ => simp [Item.lab]
  have h10 : ∀ x : Item, x.lab = 10 → ∃ y, x = .y false y := by
    intro x
    cases x with
    | z s _ | x s _ | y s _ | p s _ => cases s <;> simp [Item.lab]
    | w | boost _ => simp [Item.lab]
  have h2 : ∀ x : Item, x.lab = 2 → ∃ y, x = .p true y := by
    intro x
    cases x with
    | z s _ | x s _ | y s _ | p s _ => cases s <;> simp [Item.lab]
    | w | boost _ => simp [Item.lab]
  have h1 : ∀ x : Item, x.lab = 1 → ∃ y, x = .p false y := by
    intro x
    cases x with
    | z s _ | x s _ | y s _ | p s _ => cases s <;> simp [Item.lab]
    | w | boost _ => simp [Item.lab]
  have h16 : ∀ x : Item, x.lab = 16 → x = .w := by
    intro x
    cases x with
    | z s _ | x s _ | y s _ | p s _ => cases s <;> simp [Item.lab]
    | w | boost _ => simp [Item.lab]
  rcases hh with h|h|h|h|h
  · obtain ⟨x,y,z,hp,hx,hy,hz⟩ := view _ _ _ h
    obtain ⟨x',rfl⟩ := h14 x hx
    obtain ⟨y',rfl⟩ := h5 y hy
    obtain ⟨z',rfl⟩ := h0 z hz
    exact Or.inl ⟨true,_,_,_,hp⟩
  · obtain ⟨x,y,z,hp,hx,hy,hz⟩ := view _ _ _ h
    obtain ⟨x',rfl⟩ := h11 x hx
    obtain ⟨y',rfl⟩ := h8 y hy
    obtain ⟨z',rfl⟩ := h0 z hz
    exact Or.inl ⟨false,_,_,_,hp⟩
  · obtain ⟨x,y,z,hp,hx,hy,hz⟩ := view _ _ _ h
    obtain ⟨x',rfl⟩ := h12 x hx
    obtain ⟨y',rfl⟩ := h5 y hy
    obtain ⟨z',rfl⟩ := h2 z hz
    exact Or.inr (Or.inl ⟨true,_,_,_,hp⟩)
  · obtain ⟨x,y,z,hp,hx,hy,hz⟩ := view _ _ _ h
    obtain ⟨x',rfl⟩ := h10 x hx
    obtain ⟨y',rfl⟩ := h8 y hy
    obtain ⟨z',rfl⟩ := h1 z hz
    exact Or.inr (Or.inl ⟨false,_,_,_,hp⟩)
  · obtain ⟨x,y,z,hp,hx,hy,hz⟩ := view _ _ _ h
    obtain rfl := h16 x hx
    obtain ⟨y',rfl⟩ := h2 y hy
    obtain ⟨z',rfl⟩ := h1 z hz
    exact Or.inr (Or.inr ⟨_,_,hp⟩)

end
end MMS
