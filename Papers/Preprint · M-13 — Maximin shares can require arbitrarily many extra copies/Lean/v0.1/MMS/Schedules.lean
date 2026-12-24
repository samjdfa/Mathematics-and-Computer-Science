import MMS.Prices
/-! # The two schedules of triples and their common inventory -/
namespace MMS
open Trees List
open scoped Classical
noncomputable section

def copiesOf (R d : ℕ) := repeatEach (range R) d (fun j => j)
def zTriple (t own : Bool) (r : Row) : List Item :=
  [.z t r,.x t ((Row.src r own).partner own),.boost ((Row.src r own).reduction own)]
def yTriple (t own : Bool) (j : ℕ) : List Item :=
  [.y t j,.x t (.ix j (!own)),.p t own]
def wTriple (i : Bool) : List Item :=
  [.w,.p true (!i),.p false i]

variable {d e : ℕ} {A : Frame} {T U : Forest} {q : Quota}

def side (L : Plan A T q d e) (t own : Bool) :=
  L.rows.map (zTriple t own) ++ (copiesOf A.R d).map (yTriple t own)

def book (L : Plan A T q d e) (K : Plan A U q d 0) (i : Bool) :=
  side L true i ++ side K false (!i) ++ replicate (A.R*d) (wTriple i)

def portion (L : Plan A T q d e) (t own : Bool) (f : Item → ℤ) :=
  tot (side L t own).flatten f + (A.R:ℤ)*d*f (.p t (!own))

def columnOf (L : Plan A T q d e) := column A T L.marks q d e

def term (t own : Bool) (f : Item → ℤ) (z : Slot) : ℤ :=
  f (.x t (z.partner own)) + f (.boost (z.reduction own)) +
  match z with
  | .index j => f (.y t j) + f (.x t (.ix j (!own))) + f (.p t own) + f (.p t (!own))
  | _ => 0

theorem sum_flatten (p : List (List Item)) (f : Item → ℤ) :
    tot p.flatten f = tot p (fun l => tot l f) := by
  induction p with
  | nil => rfl
  | cons l p ih => simp [ih]

theorem column_cost (L : Plan A T q d e) (ht : Tree A.h T)
    (f : Slot → ℤ) (g : ℕ → ℤ) (hf : ∀ k y, f (.mid k y) = g k) :
    tot (columnOf L) f =
    (d:ℤ)*tot (points A T).toList (fun u => f (.leaf u)) +
    tot (range A.h) (fun k => (q k:ℤ)*g k) +
    (d:ℤ)*f (.top true) + ((e+d*(T.card-(points A T).card):ℕ):ℤ)*f (.top false) +
    (d:ℤ)*tot (range A.R) (fun j => f (.index j)) := by
  simp only [columnOf,column,tot_repeat,tot_append,repeated_total,indexes,mid_total A ht L.legal f g hf]

theorem row_valid (L : Plan A T q d e) (hb : Bounded A.h A.B T) (t : Bool) :
    ∀ r ∈ L.rows, (Item.z t r).valid A := by
  intro r hr
  have all : ∀ z ∈ columnOf L, Slot.Valid A z := column_valid A hb
  exact ⟨all _ (L.bounds.mem_iff.mp (mem_map.mpr ⟨r,hr,rfl⟩)),
    fun i => ⟨all _ ((L.parts i).mem_iff.mp (mem_map.mpr ⟨r,hr,rfl⟩)), L.le r hr i⟩⟩

theorem col_size (L : Plan A T q d e) (ht : Tree A.h T) :
    (columnOf L).length = A.R*d + d*(1+T.card) + slots A.h q + e :=
  column_size A ht L.legal e

theorem side_len (L : Plan A T q d e) (ht : Tree A.h T) (t own : Bool) :
    (side L t own).length = 2*(A.R*d) + d*(1+T.card) + slots A.h q + e := by
  have hh := L.bounds.length_eq
  rw [length_map, column_size A ht L.legal] at hh
  simp only [side,copiesOf,length_append,length_map,repeated_size,length_range]
  rw [mul_comm d A.R]
  omega

theorem portion_formula (L : Plan A T q d e) (t own : Bool) (f : Item → ℤ) :
    portion L t own f = tot L.rows (fun r => f (.z t r)) + tot (columnOf L) (term t own f) := by
  let u : Slot → ℤ := fun z => f (.x t (z.partner own)) + f (.boost (z.reduction own))
  let v : ℕ → ℤ := fun j => f (.y t j) + (f (.x t (.ix j (!own))) + f (.p t own))
  let w : Slot → ℤ := fun z => match z with
    | .index j => v j + f (.p t (!own))
    | _ => 0
  have he : tot (columnOf L) (term t own f) = tot (columnOf L) u + tot (columnOf L) w := by
    rw [← tadd]
    apply tcongr
    intro z _
    cases z <;> simp [u,v,w,term,add_assoc]
  have hw : tot (columnOf L) w =
      tot (copiesOf A.R d) v + (A.R:ℤ)*d*f (.p t (!own)) := by
    have hm : tot (mids A T L.marks q) w = 0 := by
      simp [mids,w]
    simp only [columnOf,column,tot_append,hm,repeated_total,indexes,copiesOf,tot_repeat]
    simp [w,tadd]
    ring
  have hu := tperm (L.parts own) u
  rw [tot_map] at hu
  unfold portion
  rw [he,hw,show tot (columnOf L) u = _ from hu.symm]
  rw [sum_flatten,side,tot_append,tot_map,tot_map,← add_assoc]
  simp only [zTriple,yTriple,tot_cons,tot_nil,add_zero]
  change tot L.rows (fun r => f (.z t r) + u (Row.src r own)) +
    tot (copiesOf A.R d) v + _ = _
  rw [tadd]
  ring

theorem book_tot (L : Plan A T q d e) (K : Plan A U q d 0)
    (i : Bool) (f : Item → ℤ) :
    tot (book L K i).flatten f =
      portion L true i f + portion K false (!i) f + (A.R:ℤ)*d*f .w := by
  unfold portion
  rw [book,List.flatten_append,List.flatten_append,tot_append,tot_append,
    sum_flatten (replicate _ _),tot_repeat]
  simp only [wTriple,tot_cons,tot_nil,Nat.cast_mul,Bool.not_not]
  ring

def shift (A : Frame) (q : Quota) (d : ℕ) (f : Item → ℤ) :=
  tot (range A.h) (fun k => (q k:ℤ)*(f (.boost (.mid k)) - f (.boost .zero))) +
    (d:ℤ)*(f (.boost .zero) - f (.boost .best))

theorem portion_diff (L : Plan A T q d e) (ht : Tree A.h T) (t : Bool) (f : Item → ℤ) :
    portion L t true f - portion L t false f = shift A q d f := by
  rw [portion_formula,portion_formula,add_sub_add_left_eq_sub,← tsub]
  let g := fun k => f (.boost (.mid k))-f (.boost .zero)
  rw [column_cost L ht _ g (by intro k y; simp [g,term,Slot.partner,Slot.reduction])]
  have hidx : ∀ j, term t true f (.index j) - term t false f (.index j) = 0 := by
    intro j
    simp [term,Slot.partner,Slot.reduction]
    ring
  simp only [hidx,tot_const,mul_zero]
  simp [term,Slot.partner,Slot.reduction,shift,g]

theorem same_book (L : Plan A T q d e) (K : Plan A U q d 0)
    (ht : Tree A.h T) (hu : Tree A.h U) (i : Bool) :
    (book L K true).flatten.Perm (book L K i).flatten := by
  apply same_supply
  intro f
  cases i with
  | true => rfl
  | false =>
    simp only [book_tot,Bool.not_true,Bool.not_false]
    have := portion_diff L ht true f
    have := portion_diff K hu false f
    omega

def Precise (A : Frame) (i : Bool) (t : List Item) :=
  t.length = 3 ∧ tot t Item.lab = 19 ∧ tot t (Item.score A i) = 0 ∧
    ∀ g ∈ t, Item.valid A g

theorem side_exact (L : Plan A T q d e) (hb : Bounded A.h A.B T)
    (i t : Bool) : ∀ l ∈ side L t (decide (t=i)), Precise A i l := by
  intro l hl
  rcases List.mem_append.mp hl with hh|hh
  · obtain ⟨r,hr,rfl⟩ := mem_map.mp hh
    have hv := row_valid L hb t _ hr
    have eq := partner_ok A (hv.2 (decide (t=i))).1 (decide (t=i))
    refine ⟨rfl,by cases t <;> simp [zTriple,Item.lab],?_,?_⟩
    · simp only [zTriple,tot_cons,tot_nil,Item.score]
      omega
    · simp only [zTriple,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨hv,eq.1,eq.2.1⟩
  · obtain ⟨j,hj,rfl⟩ := mem_map.mp hh
    obtain ⟨j0,hj0,rfl⟩ := repeated_mem hj
    have hv := mem_range.mp hj0
    refine ⟨rfl,by cases t <;> simp [yTriple,Item.lab],?_,?_⟩
    · cases t <;> cases i <;> simp [yTriple,Item.score,X.r,pval] <;> omega
    · simp [yTriple,Item.valid,X.valid,hv]

theorem book_exact (L : Plan A T q d e) (K : Plan A U q d 0)
    (ht : Bounded A.h A.B T) (hu : Bounded A.h A.B U)
    (i : Bool) : ∀ l ∈ book L K i, Precise A i l := by
  intro l hl
  simp only [book,List.mem_append] at hl
  rcases hl with (h|h)|h
  · exact side_exact L ht i true l (by simpa using h)
  · exact side_exact K hu i false l (by simpa using h)
  · rw [(List.mem_replicate.mp h).2]
    cases i <;> simp [Precise,wTriple,Item.lab,Item.score,pval,Item.valid]

end
end MMS
