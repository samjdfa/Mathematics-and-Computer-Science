import MMS.Mass
/-! # Exact additive values in a common denominator -/
namespace MMS
open Trees List
open scoped Classical
noncomputable section

variable (A : Frame) (b : ℕ)
def center := 1000*((b:ℤ)+1)*(A.F:ℤ)
def unit := 3*center A b
def value (i : Bool) (g : Item) : ℤ :=
  center A b + 4*(A.F:ℤ)*(3*g.lab-19) + 3*g.score A i

theorem fpos : 0 < (A.F:ℤ) := by
  have := A.mpos
  have := A.cap_min
  omega

theorem cenPos : 0 < center A b := by
  have := fpos A
  unfold center
  positivity

theorem center_lower : 1000*(A.F:ℤ) ≤ center A b := by
  have h := fpos A
  unfold center
  nlinarith [Int.ofNat_nonneg b]

theorem val_bounds (i : Bool) (g : Item) (hg : g.valid A) :
    center A b - 120*(A.F:ℤ) ≤ value A b i g ∧
    value A b i g ≤ center A b + 120*(A.F:ℤ) := by
  obtain ⟨h1,h2⟩ := lab_range g
  obtain ⟨h3,h4⟩ := score_range A i g hg
  have hf := fpos A
  have h5 := Int.mul_le_mul_of_nonneg_left h1 hf.le
  have h6 := Int.mul_le_mul_of_nonneg_left h2 hf.le
  unfold value
  constructor <;> linarith

theorem half_bounds (i : Bool) (g : Item) (hg : g.valid A) :
    0 < value A b i g ∧ 2*value A b i g < unit A b := by
  have := val_bounds A b i g hg
  have := center_lower A b
  have := fpos A
  unfold unit
  omega

theorem tolerance (a : ℕ) (ha : 0 < a) (i : Bool) (g : Item) (hg : g.valid A) :
    0 < value A b i g ∧
    -(3*unit A b*(a:ℤ)) < (b:ℤ)*(3*value A b i g-unit A b) ∧
    (b:ℤ)*(3*value A b i g-unit A b) < 3*unit A b*(a:ℤ) := by
  refine ⟨(half_bounds A b i g hg).1,?_⟩
  obtain ⟨h1,h2⟩ := val_bounds A b i g hg
  have hf := fpos A
  have hb := Int.ofNat_nonneg b
  have h3 := Int.mul_le_mul_of_nonneg_left h1 hb
  have h4 := Int.mul_le_mul_of_nonneg_left h2 hb
  have h5 := Int.mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ a by omega) (cenPos A b).le
  have h6 : (b:ℤ)*A.F ≥ 0 := mul_nonneg hb hf.le
  unfold unit
  have he : center A b = 1000*((b:ℤ)+1)*A.F := rfl
  constructor <;> linarith

theorem tot_value (i : Bool) (l : List Item) :
    tot l (value A b i) = (l.length:ℤ)*center A b +
      4*(A.F:ℤ)*(3*tot l Item.lab-19*l.length) + 3*tot l (Item.score A i) := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [tot_cons,tot_cons,tot_cons,ih,length_cons,Nat.cast_succ,value]
    ring

theorem exact_value (i : Bool) (l : List Item) (he : Precise A i l) :
    tot l (value A b i) = unit A b := by
  rw [tot_value,he.1,he.2.1,he.2.2.1]
  simp [unit]

theorem triple_test (i : Bool) (l : List Item) (hl : l.length = 3)
    (hv : ∀ g ∈ l, g.valid A) (ha : unit A b ≤ tot l (value A b i)) :
    19 ≤ tot l Item.lab ∧ (tot l Item.lab = 19 → 0 ≤ tot l (Item.score A i)) := by
  have hh : tot l (Item.score A i) ≤ tot l (fun _ => (A.F:ℤ)) :=
    tle fun x hx => (score_range A i x (hv x hx)).2
  rw [tot_const,hl] at hh
  rw [tot_value,hl,unit] at ha
  norm_num at ha hh
  have hf := fpos A
  constructor
  · apply le_of_not_gt
    intro h
    have h1 : tot l Item.lab ≤ 18 := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 hf.le
    linarith
  · intro he
    rw [he] at ha
    linarith

theorem worth_tot (I : Good → Item) (l : Bundle) (f : Item → ℤ) :
    worth (fun g => f (I g)) l = tot (l.map I) f := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [worth,map_cons,tot_cons,ih]

theorem shape_of_value (I : Good → Item) (i : Bool) (l : Bundle)
    (hv : ∀ g ∈ l.map I, g.valid A)
    (ha : unit A b ≤ worth (fun g => value A b i (I g)) l) :
    Shape (fun g => (I g).lab) l := by
  rw [worth_tot I l (value A b i)] at ha
  have hm : tot (l.map I) (fun _ => (0:ℤ)) ≤ tot (l.map I) Item.lab :=
    tle fun x _ => (lab_range x).1
  have hl : 3 ≤ l.length := by
    have hu : tot (l.map I) (value A b i) ≤ tot (l.map I) (fun _ => center A b+120*(A.F:ℤ)) :=
      tle fun x hx => (val_bounds A b i x (hv x hx)).2
    rw [tot_const,length_map] at hu
    have hf := fpos A
    have hh := center_lower A b
    apply le_of_not_gt
    intro h
    have hh' := Int.mul_le_mul_of_nonneg_right (show (l.length:ℤ) ≤ 2 by omega)
      (show 0 ≤ center A b+120*(A.F:ℤ) by omega)
    unfold unit at ha
    linarith
  unfold Shape
  rw [worth_tot I l Item.lab]
  rw [tot_const,mul_zero] at hm
  exact ⟨hl,hm,fun he => (triple_test A b i _ (by rw [length_map,he]) hv ha).1⟩

/-- Transport an exact schedule of item types to a partition of distinct IDs. -/
theorem lift_schedule (I : Good → Item) (p : List (List Item)) (q : Bundle)
    (he : q.map I = p.flatten) :
    ∃ a : Allocation, flatten a = q ∧ a.map (List.map I) = p := by
  induction p generalizing q with
  | nil =>
    simp at he
    exact ⟨[],by simp [flatten,he]⟩
  | cons l p ih =>
    rw [List.flatten_cons] at he
    obtain ⟨b,r,rfl,hb,hr⟩ := List.map_eq_append_iff.mp he
    obtain ⟨a,ha,hp⟩ := ih r hr
    exact ⟨b::a,by simp [flatten,ha,hb,hp]⟩

theorem exact_partition {n : ℕ} (I : Good → Item) (i : Bool)
    (p : List (List Item)) (hp : p.length = n)
    (he : ((List.range (3*n)).map I).Perm p.flatten)
    (h : ∀ x ∈ p, Precise A i x) :
    ExactTriples n (3*n) (fun g => value A b i (I g)) (unit A b) := by
  obtain ⟨q,hq,hqq⟩ := map_lift I _ _ he
  obtain ⟨a,ha,hpa⟩ := lift_schedule I p q hqq
  refine ⟨a,⟨?_,by rw [ha]; exact hq⟩,List.all_eq_true.mpr ?_⟩
  · rw [← hp,← hpa,length_map]
  · intro l hl
    have he' := h (l.map I) (by rw [← hpa]; exact mem_map.mpr ⟨l,hl,rfl⟩)
    apply decide_eq_true
    rw [worth_tot I l (value A b i)]
    exact ⟨by simpa using he'.1,exact_value A b i _ he'⟩

end
end MMS
