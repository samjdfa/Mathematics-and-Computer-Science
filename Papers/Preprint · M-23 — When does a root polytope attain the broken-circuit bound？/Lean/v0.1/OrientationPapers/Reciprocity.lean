import OrientationPapers.LayerTransfer

namespace Papers.Layers
open Papers
variable {V α β : Type}

def total (xs : List α) (f : α → Int) := (xs.map f).sum

theorem isum_perm {a b : List Int} (p : a.Perm b) : a.sum=b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Int.add_left_comm]
  | trans _ _ i j => exact i.trans j

theorem total_neg (xs : List α) (f : α → Int) :
    total xs (fun x => -f x) = -total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => unfold total at *; simp [ih,Int.neg_add]

theorem total_zero (xs : List α) (f : α → Int) (z : ∀ x ∈ xs, f x=0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e := ih (fun y hy => z y (by simp [hy]))
    unfold total at *; simp [e,z x (by simp)]

theorem total_add (xs : List α) (f g : α → Int) :
    total xs (fun x => f x+g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => unfold total at *; simp [ih]; omega

theorem total_mul (xs : List α) (c : Int) (f : α → Int) :
    total xs (fun x => c*f x) = c*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => unfold total at *; simp [ih,Int.mul_add]

theorem total_right (xs : List α) (c : Int) (f : α → Int) :
    total xs (fun x => f x*c) = total xs f*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => unfold total at *; simp [ih,Int.add_mul]

theorem commute (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (total_zero ys _ (by intro y _; rfl)).symm
  | cons x xs ih =>
    change total ys (f x) + total xs (fun x => total ys (f x)) =
      total ys (fun y => f x y + total xs (fun x => f x y))
    rw [total_add,ih]

theorem one_term (E : Enumeration α) (f : α → Int) (x : α)
    (h : ∀ y, y≠x → f y=0) : total E.items f = f x := by
  classical
  have p := List.perm_cons_erase (E.full x)
  have no := (List.nodup_cons.mp (E.unique.perm p)).1
  have z := total_zero (E.items.erase x) f (fun y hy => h y (fun e => no (e ▸ hy)))
  unfold total at *
  rw [isum_perm (p.map f)]
  simp [z]

def Ranked (es : List (Arc V)) := ∃ rank : V → Nat, ∀ e ∈ es, rank e.1 < rank e.2

theorem pick_sink (E : Enumeration V) (es : List (Arc V)) (ranked : Ranked es)
    (a b : Mask V) (h : Sub a b) (ne : a≠b) :
    ∃ v, a v=false ∧ b v=true ∧ ∀ e ∈ es, (e.1=v → enters a b e.2=false) ∧ e.1≠e.2 := by
  obtain ⟨rank,up⟩ := ranked
  have yes : E.items.filter (enters a b) ≠ [] := by
    intro no
    apply ne; apply Sub.anti h
    intro x hx
    have u := List.filter_eq_nil_iff.mp no x (E.full _)
    cases e : a x <;> simp_all [enters]
  obtain ⟨v,hv,m⟩ := max_on rank _ yes
  have t := (List.mem_filter.mp hv).2
  simp [enters] at t
  refine ⟨v,t.1,t.2,?_⟩
  intro e he
  have u := up _ he
  constructor
  · intro eq
    rw [eq] at u
    cases z : enters a b e.2
    · rfl
    · have l := m _ (List.mem_filter.mpr ⟨E.full _,z⟩); omega
  · intro bad; rw [bad] at u; omega

noncomputable def inverseEdge (E : Enumeration V) (w : Arc V → Int)
    (es : List (Arc V)) (m b : Mask V) := sign E m * sign E b * edge w es true m b

open Classical in
theorem inverse_entry (E : Enumeration V) (P : Enumeration (Mask V)) (es : List (Arc V))
    (ranked : Ranked es) (w : Arc V → Int) (a b : Mask V) :
    total P.items (fun m => edge w es false a m * inverseEdge E w es m b) =
      (if a=b then (1:Int) else 0) := by
  classical
  let f := fun m => edge w es false a m * inverseEdge E w es m b
  have bad (m) (no : ¬ (Sub a m ∧ Sub m b)) : f m=0 := by
    by_cases h : Sub a m
    · have n : ¬ Sub m b := fun u => no ⟨h,u⟩
      simp [f,inverseEdge,edge,n]
    · simp [f,edge,h]
  by_cases e : a=b
  · subst b
    rw [one_term P f a (fun m n => bad m (fun u => n (Sub.anti u.2 u.1)))]
    simp [f,inverseEdge,diagonal,signs]
  rw [if_neg e]
  by_cases h : Sub a b
  · obtain ⟨v,ha,hb,sink⟩ := pick_sink E es ranked a b h e
    have canc : ∀ m, f (toggle v m) = -f m := by
      intro m
      by_cases good : Sub a m ∧ Sub m b
      · have pair := (stays ha hb m).mpr good
        have rel := same_weight w es a b m v ha hb good.1 good.2 sink
        have rearrange (x y z u : Int) : x*(y*z*u)=(x*u)*(y*z) := by ac_rfl
        simp only [f,inverseEdge,edge,if_pos pair.1,if_pos pair.2,if_pos good.1,if_pos good.2,
          toggled_sign]
        rw [rearrange,rel,Int.neg_mul,Int.mul_neg,rearrange (factors w false a m es)]
      · rw [bad _ (fun g => good ((stays ha hb m).mp g)),bad _ good,Int.neg_zero]
    have eq := isum_perm ((P.reindex (toggle v) (toggle v) (undo v)).map f)
    rw [List.map_map] at eq
    change total P.items (fun m => f (toggle v m)) = total P.items f at eq
    simp only [canc,total_neg] at eq
    change total P.items f=0; omega
  · exact total_zero P.items f (fun m _ => bad m (fun u => h (Sub.trans u.1 u.2)))


noncomputable def advance (P : Enumeration (Mask V)) (es : List (Arc V))
    (w : Arc V → Int) (strict : Bool) (x : Mask V → Int) (b : Mask V) :=
  total P.items (fun a => x a * edge w es strict a b)

noncomputable def retreat (E : Enumeration V) (P : Enumeration (Mask V)) (es : List (Arc V))
    (w : Arc V → Int) (x : Mask V → Int) (b : Mask V) :=
  total P.items (fun a => x a * inverseEdge E w es a b)

theorem undo_layer (E : Enumeration V) (P : Enumeration (Mask V)) (es : List (Arc V))
    (ranked : Ranked es) (w : Arc V → Int) (x : Mask V → Int) :
    retreat E P es w (advance P es w false x) = x := by
  classical
  funext b
  unfold retreat advance
  simp only [← total_right,Int.mul_assoc]
  rw [commute]
  simp only [total_mul,inverse_entry E P es ranked]
  rw [one_term P _ b (by intro a h; simp [h])]
  simp

open Classical in
noncomputable def start (a : Mask V) : Int := if a = (fun _ => false) then 1 else 0

noncomputable def layers (P : Enumeration (Mask V)) (es : List (Arc V))
    (w : Arc V → Int) (strict : Bool) : Nat → Mask V → Int
  | 0 => start
  | n+1 => advance P es w strict (layers P es w strict n)

noncomputable def backward (E : Enumeration V) (P : Enumeration (Mask V))
    (es : List (Arc V)) (w : Arc V → Int) : Nat → Mask V → Int
  | 0 => start
  | n+1 => retreat E P es w (backward E P es w n)

theorem signed_layers (E : Enumeration V) (P : Enumeration (Mask V)) (es : List (Arc V))
    (w : Arc V → Int) (n : Nat) (a : Mask V) :
    backward E P es w n a = sign E a * layers P es w true n a := by
  classical
  induction n generalizing a with
  | zero =>
    by_cases h : a=(fun _ => false)
    · subst a
      have e : E.items.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
      simp [backward,layers,sign,e]
    · simp [backward,layers,start,h]
  | succ n ih =>
    rw [backward,layers,retreat,advance,← total_mul]
    apply congrArg (total P.items)
    funext b
    rw [ih,inverseEdge]
    have h (x y z u : Int) : x*y*(x*z*u)=(x*x)*(z*(y*u)) := by ac_rfl
    rw [h,signs,Int.one_mul]

/-- Every continuation of the weak position recurrence across zero has
the same negative values. The empty initial mask has coefficient one. -/
theorem position_reciprocity (E : Enumeration V) (P : Enumeration (Mask V))
    (es : List (Arc V)) (ranked : Ranked es) (w : Arc V → Int)
    (F : Int → Mask V → Int) (init : F 0=start)
    (step : ∀ i, F (i+1)=advance P es w false (F i)) (n : Nat) :
    (-1:Int)^E.items.length * F (-(n:Int)) (fun _ => true) =
      layers P es w true n (fun _ => true) := by
  have eq : F (-(n:Int))=backward E P es w n := by
    induction n with
    | zero => simpa [backward] using init
    | succ n ih =>
      rw [backward,← ih]
      have h := step (-((n+1:Nat):Int))
      rw [show -((n+1:Nat):Int)+1=-(n:Int) by omega] at h
      rw [h,undo_layer E P es ranked]
  let a : Mask V := fun _ => true
  have h : (-1:Int)^E.items.length=sign E a := by
    have e : E.items.filter a=E.items := List.filter_eq_self.mpr (by simp [a])
    simp [sign,e]
  rw [eq,signed_layers,h,← Int.mul_assoc,signs,Int.one_mul]


theorem zeros_strict (E : Enumeration V) (x y : Mask V) (xy : Sub x y) (ne : x≠y) :
    (E.items.filter (fun v => !y v)).length < (E.items.filter (fun v => !x v)).length := by
  classical
  have someV : ∃ v, enters x y v=true := by
    apply Classical.byContradiction
    intro no
    apply ne; apply Sub.anti xy
    intro v hv
    cases e : x v
    · exact False.elim (no ⟨v,by simp [enters,e,hv]⟩)
    · rfl
  obtain ⟨v,hv⟩ := someV
  simp [enters] at hv
  let ys := E.items.filter (fun v => !y v)
  have no : v ∉ ys := by simp [ys,hv.2]
  have nd : ys.Nodup := E.unique.sublist (List.filter_sublist ..)
  apply Graph.subset_len (v::ys) _ (List.nodup_cons.mpr ⟨no,nd⟩)
  intro z hz
  rcases List.mem_cons.mp hz with h|h
  · subst z; simp [hv.1,E.full]
  · have u := List.mem_filter.mp h
    have q := xy z
    cases ax : x z <;> cases by' : y z <;> simp_all [E.full]

theorem retreat_inj (E : Enumeration V) (P : Enumeration (Mask V)) (es : List (Arc V))
    (w : Arc V → Int) (x y : Mask V → Int) (h : retreat E P es w x = retreat E P es w y) :
    x=y := by
  classical
  let bad := P.items.filter (fun v => x v != y v)
  by_cases z : bad=[]
  · funext v
    have no := List.filter_eq_nil_iff.mp z v (P.full _)
    simpa using no
  obtain ⟨v,hv,m⟩ := max_on (fun a => (E.items.filter (fun i => !a i)).length) bad z
  have ne : x v ≠ y v := by simpa [bad,P.full] using hv
  let u := fun a => x a * inverseEdge E w es a v
  let r := fun a => y a * inverseEdge E w es a v
  have same (a) (ha : a≠v) : u a=r a := by
    by_cases av : Sub a v
    · have eq : x a=y a := by
        by_cases e : x a=y a
        · exact e
        have l := m a (by simp [bad,P.full,e])
        exact False.elim ((Nat.not_lt_of_ge l) (zeros_strict E a v av ha))
      simp [u,r,eq]
    · simp [u,r,inverseEdge,edge,av]
  have p := List.perm_cons_erase (P.full v)
  have no := (List.nodup_cons.mp (P.unique.perm p)).1
  have eq := congrFun h v
  change (P.items.map u).sum=(P.items.map r).sum at eq
  rw [isum_perm (p.map u),isum_perm (p.map r),List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
    show (P.items.erase v).map u=(P.items.erase v).map r from
      List.map_congr_left (fun a ha => same a (fun e => no (e ▸ ha)))] at eq
  have e : u v=r v := by omega
  simp [u,r,inverseEdge,diagonal,signs] at e
  exact False.elim (ne e)

noncomputable def continuation (E : Enumeration V) (P : Enumeration (Mask V))
    (es : List (Arc V)) (w : Arc V → Int) : Int → Mask V → Int
  | .ofNat n => layers P es w false n
  | .negSucc n => backward E P es w (n+1)

theorem continuation_step (E : Enumeration V) (P : Enumeration (Mask V))
    (es : List (Arc V)) (ranked : Ranked es) (w : Arc V → Int) (i : Int) :
    continuation E P es w (i+1) =
      advance P es w false (continuation E P es w i) := by
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    apply retreat_inj E P es w
    rw [undo_layer E P es ranked]
    cases n <;> rfl

theorem signed_position_identity (E : Enumeration V) (P : Enumeration (Mask V))
    (es : List (Arc V)) (ranked : Ranked es) (w : Arc V → Int) (n : Nat) :
    (-1:Int)^E.items.length * continuation E P es w (-(n:Int)) (fun _ => true) =
      layers P es w true n (fun _ => true) :=
  position_reciprocity E P es ranked w _ rfl (continuation_step E P es ranked w) n

end Papers.Layers
