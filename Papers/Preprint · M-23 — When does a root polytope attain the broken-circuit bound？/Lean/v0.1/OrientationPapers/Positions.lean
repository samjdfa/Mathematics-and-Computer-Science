import OrientationPapers.Reciprocity

/-! Positions in the palette 0,...,n-1, with the value n reserved
for vertices that have yet to enter. -/
namespace Papers.Layers
variable {V α β : Type}

theorem flat_unique (xs : List α) (g : α → List β) (d : xs.Nodup)
    (u : ∀ x, (g x).Nodup) (disj : ∀ x z y, y ∈ g x → y ∈ g z → x=z) :
    (xs.flatMap g).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp d
    rw [List.flatMap_cons]
    apply Graph.append_nd _ _ (u _) (ih d)
    intro y e m
    obtain ⟨z,hz,j⟩ := List.mem_flatMap.mp m
    exact ne ((disj _ _ _ e j).symm ▸ hz)

theorem map_unique (xs : List α) (g : α → β) (d : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, g x=g y → x=y) : (xs.map g).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp d
    refine List.nodup_cons.mpr ⟨?_,ih d (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))⟩
    intro e
    obtain ⟨y,hy,m⟩ := List.mem_map.mp e
    exact ne ((inj y (by simp [hy]) x (by simp) m) ▸ hy)

theorem int_append (xs ys : List Int) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs <;> simp_all [Int.add_assoc]

theorem flat_total (xs : List α) (g : α → List β) (f : β → Int) :
    total (xs.flatMap g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => unfold total at *; simp only [List.flatMap_cons,List.map_append,
      int_append,List.map_cons,List.sum_cons,ih]

abbrev Placement (V : Type) := V → Nat
def Fits (n : Nat) (b : Mask V) (p : Placement V) :=
  ∀ x, if b x then p x < n else p x = n

def put (n : Nat) (b : Mask V) (p : Placement V) : Placement V :=
  fun x => if b x then p x else n+1

open Classical in
noncomputable def placements (P : Enumeration (Mask V)) : Nat → Mask V → List (Placement V)
  | 0,b => if b=(fun _ => false) then [fun _ => 0] else []
  | n+1,b => P.items.flatMap (fun a =>
      if Sub a b then (placements P n a).map (put n b) else [])

def before (n : Nat) (p : Placement V) : Mask V := fun x => decide (p x<n)
def truncateAt (n : Nat) (p : Placement V) : Placement V := fun x => min n (p x)

theorem put_props {n} {a b : Mask V} {p : Placement V} (s : Sub a b) (h : Fits n a p) :
    Fits (n+1) b (put n b p) ∧ before n (put n b p)=a ∧ truncateAt n (put n b p)=p := by
  refine ⟨?_,?_,?_⟩
  · intro x
    have u := h x; have z := s x
    cases e : a x <;> cases d : b x <;> simp [e,d,put] at * <;> omega
  · funext x
    have u := h x; have z := s x
    cases e : a x <;> cases d : b x <;> simp [e,d,put,before] at * <;> omega
  · funext x
    have u := h x; have z := s x
    cases e : a x <;> cases d : b x <;> simp [e,d,put,truncateAt] at * <;> omega

theorem unput {n} {b : Mask V} {p : Placement V} (h : Fits (n+1) b p) :
    Sub (before n p) b ∧ Fits n (before n p) (truncateAt n p) ∧
      put n b (truncateAt n p) = p := by
  refine ⟨?_,?_,?_⟩
  · intro x; have u := h x
    cases d : b x <;> simp [before,d] at * <;> omega
  · intro x; simp [before,truncateAt]; split <;> omega
  · funext x; have u := h x
    cases d : b x <;> simp [put,d,truncateAt] at * <;> omega

theorem listed (P : Enumeration (Mask V)) (n) (b : Mask V) (p : Placement V) :
    p ∈ placements P n b ↔ Fits n b p := by
  classical
  induction n generalizing b p with
  | zero =>
    rw [placements]
    constructor
    · split
      · rename_i e; subst b; simp; rintro rfl; simp [Fits]
      · simp
    · intro h
      have e : b=(fun _ => false) := by
        funext x; have := h x; cases d : b x <;> simp_all
      subst b
      simp [Fits] at h
      exact (by simp [funext h])
  | succ n ih =>
    rw [placements,List.mem_flatMap]
    constructor
    · rintro ⟨a,_,u⟩
      split at u
      · rename_i s
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp u
        exact (put_props s ((ih _ _).mp hq)).1
      · simp at u
    · intro h
      obtain ⟨s,f,e⟩ := unput h
      exact ⟨_,P.full _,by rw [if_pos s]; exact List.mem_map.mpr ⟨_,(ih _ _).mpr f,e⟩⟩

theorem unique_placements (P : Enumeration (Mask V)) (n) (b : Mask V) :
    (placements P n b).Nodup := by
  classical
  induction n generalizing b with
  | zero => rw [placements]; split <;> simp
  | succ n ih =>
    rw [placements]
    apply flat_unique _ _ P.unique
    · intro a
      split
      · rename_i s
        apply map_unique _ _ (ih a)
        intro p hp q hq e
        have p' := (put_props s ((listed _ _ _ _).mp hp)).2.2
        have q' := (put_props s ((listed _ _ _ _).mp hq)).2.2
        rw [e,q'] at p'
        exact p'.symm
      · simp
    · intro a c p ha hc
      split at ha <;> try simp only [List.not_mem_nil] at ha
      rename_i s
      split at hc <;> try simp only [List.not_mem_nil] at hc
      rename_i t
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      obtain ⟨r,hr,e⟩ := List.mem_map.mp hc
      have q' := (put_props s ((listed _ _ _ _).mp hq)).2.1
      have r' := (put_props t ((listed _ _ _ _).mp hr)).2.1
      rw [e,q'] at r'; exact r'

end Papers.Layers
