import OrientationPapers.Finite
import OrientationPapers.GraphBase

/-! Position layers for a weighted DAG. An arc earns its factor when the
head enters a layer and the tail is already present (strict) or is present
by the end of that layer (weak). Failed tests earn the factor one. -/
namespace Papers.Layers
open Papers
variable {V : Type}
abbrev Mask (V : Type) := V → Bool
abbrev Arc (V : Type) := V × V
def Sub (a b : Mask V) := ∀ x, a x=true → b x=true
theorem Sub.refl (a : Mask V) : Sub a a := fun _ h => h
theorem Sub.trans {a b c : Mask V} (h : Sub a b) (g : Sub b c) : Sub a c :=
  fun x hx => g x (h x hx)
theorem Sub.anti {a b : Mask V} (h : Sub a b) (g : Sub b a) : a=b := by
  funext x
  have t := h x; have u := g x
  cases e : a x <;> cases f : b x <;> simp_all

def enters (a b : Mask V) (x : V) := !a x && b x

def earned (strict : Bool) (a b : Mask V) (e : Arc V) :=
  enters a b e.2 && (if strict then a e.1 else b e.1)

def factors (w : Arc V → Int) (strict : Bool) (a b : Mask V) : List (Arc V) → Int
  | [] => 1
  | e::es => (if earned strict a b e then w e else 1) * factors w strict a b es

open Classical in
noncomputable def edge (w : Arc V → Int) (es : List (Arc V)) (strict : Bool)
    (a b : Mask V) := if Sub a b then factors w strict a b es else 0

def sign (E : Enumeration V) (a : Mask V) : Int := (-1)^((E.items.filter a).length)

theorem signs (E : Enumeration V) (a : Mask V) : sign E a * sign E a = 1 := by
  unfold sign
  generalize (E.items.filter a).length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,Int.mul_neg_one,Int.neg_mul,Int.mul_neg,Int.neg_neg,ih]

theorem diagonal (w : Arc V → Int) (es : List (Arc V)) (strict : Bool) (a : Mask V) :
    edge w es strict a a = 1 := by
  unfold edge
  rw [if_pos (Sub.refl a)]
  induction es with
  | nil => rfl
  | cons e es ih => cases h : a e.2 <;> simp [factors,earned,enters,h,ih]

theorem max_on (rank : V → Nat) (xs : List V) (h : xs ≠ []) :
    ∃ v ∈ xs, ∀ u ∈ xs, rank u ≤ rank v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases nil : xs=[]
    · subst xs; exact ⟨x,by simp⟩
    obtain ⟨y,hy,maxy⟩ := ih nil
    by_cases e : rank x ≤ rank y
    · refine ⟨y,by simp [hy],?_⟩
      intro u hu; rcases List.mem_cons.mp hu with rfl|m
      · exact e
      · exact maxy _ m
    · refine ⟨x,by simp,?_⟩
      intro u hu; rcases List.mem_cons.mp hu with rfl|m
      · exact Nat.le_refl _
      · have := maxy _ m; omega

variable [DecidableEq V]

def toggle (v : V) (a : Mask V) (x : V) := if x=v then !a x else a x

theorem undo (v : V) (a : Mask V) : toggle v (toggle v a) = a := by
  funext x; by_cases h : x=v <;> simp [toggle,h]

theorem toggled_sign (E : Enumeration V) (v : V) (a : Mask V) :
    sign E (toggle v a) = -sign E a := by
  have p := List.perm_cons_erase (E.full v)
  have no := (List.nodup_cons.mp (E.unique.perm p)).1
  have eq : (E.items.erase v).filter (toggle v a) = (E.items.erase v).filter a := by
    apply List.filter_congr
    intro x hx
    have ne : x≠v := fun h => no (h ▸ hx)
    simp [toggle,ne]
  unfold sign
  rw [(p.filter _).length_eq,(p.filter a).length_eq,List.filter_cons,List.filter_cons,eq]
  cases h : a v <;> simp [toggle,h,Int.pow_succ]

theorem stays {a b : Mask V} {v : V} (ha : a v=false) (hb : b v=true) (m : Mask V) :
    (Sub a (toggle v m) ∧ Sub (toggle v m) b) ↔ Sub a m ∧ Sub m b := by
  have imp (n : Mask V) (h : Sub a n ∧ Sub n b) :
      Sub a (toggle v n) ∧ Sub (toggle v n) b := by
    constructor
    · intro x hx
      by_cases e : x=v
      · subst x; simp [ha] at hx
      · simp [toggle,e,h.1 x hx]
    · intro x hx
      by_cases e : x=v
      · subst x; exact hb
      · exact h.2 _ (by simpa [toggle,e] using hx)
  exact ⟨fun h => by simpa [undo] using imp _ h,imp m⟩

theorem one_factor (w : Arc V → Int) (a b m : Mask V) (v : V) (e : Arc V)
    (ha : a v=false) (hb : b v=true) (lo : Sub a m) (hi : Sub m b)
    (out : e.1=v → enters a b e.2=false) (ne : e.1 ≠ e.2) :
    (if earned false a (toggle v m) e then w e else 1) *
      (if earned true (toggle v m) b e then w e else 1) =
    (if earned false a m e then w e else 1) * (if earned true m b e then w e else 1) := by
  by_cases y : e.2=v
  · have x : e.1≠v := fun h => ne (h.trans y.symm)
    cases h : m v <;> simp [earned,enters,toggle,x,y,h,ha,hb]
  by_cases x : e.1=v
  · have k := out x
    have l := lo e.2; have u := hi e.2
    have e1 : enters a m e.2=false := by
      unfold enters at *
      cases aa : a e.2 <;> cases bb : b e.2 <;> cases mm : m e.2 <;> simp_all
    have e2 : enters m b e.2=false := by
      unfold enters at *
      cases aa : a e.2 <;> cases bb : b e.2 <;> cases mm : m e.2 <;> simp_all
    unfold enters at e1 e2
    simp [earned,enters,toggle,y,e1,e2]
  · simp [earned,enters,toggle,x,y]

theorem same_weight (w : Arc V → Int) (es : List (Arc V)) (a b m : Mask V) (v : V)
    (ha : a v=false) (hb : b v=true) (lo : Sub a m) (hi : Sub m b)
    (sink : ∀ e ∈ es, (e.1=v → enters a b e.2=false) ∧ e.1≠e.2) :
    factors w false a (toggle v m) es * factors w true (toggle v m) b es =
      factors w false a m es * factors w true m b es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨o,n⟩ := sink e (by simp)
    have h := ih (fun z hz => sink z (by simp [hz]))
    have mul (x y z u : Int) : x*y*(z*u)=x*z*(y*u) := by ac_rfl
    simp only [factors]
    rw [mul,one_factor w a b m v e ha hb lo hi o n,h]
    exact mul _ _ _ _

end Papers.Layers
