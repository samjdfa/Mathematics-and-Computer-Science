import MMS.Main
import MMS.Examples

/-!
# The 58-agent instance

Recover every score and both dual weights from the original tables.
The check covers all 174 identifiers, including duplicate rows. A
copy-free allocation would use every good in a proper triple. The
single best good can occur in at most one of the two Z classes.
-/
namespace MMS.Finite
open FiftyEightDual List
set_option maxRecDepth 20000
set_option maxHeartbeats 0
deriving instance DecidableEq for CertRow

def lab (g : Good) : ℤ :=
  if g < 14 then 14 else if g < 24 then 12 else if g < 48 then 5 else
  if g < 68 then 2 else if g < 82 then 11 else if g < 92 then 10 else
  if g < 116 then 8 else if g < 136 then 1 else if g < 146 then 16 else 0

def group (i : Bool) : Valuation := if i then FiftyEight.v1 else FiftyEight.v2
def dual (s : Bool) : Valuation := lookup 0 (if s then weights1 else weights2)
def base (l : ℤ) := 400000+4000*(3*l-19)
def row (g : Good) : CertRow :=
  ⟨(FiftyEight.v1 g - base (lab g))/3, (FiftyEight.v2 g - base (lab g))/3,
    dual true g,dual false g,decide (g=146)⟩

def bucket (k : ℤ) : List CertRow :=
  if k = 14 then z1 else if k = 11 then z2 else if k = 12 then y1 else
  if k = 10 then y2 else if k = 16 then ww else if k = 5 then x1 else
  if k = 8 then x2 else if k = 2 then p1 else if k = 1 then p2 else d

def fits (g : Good) (i : Bool) :=
  group i g = base (lab g) + 3*(row g).score i ∧
  -1000 ≤ (row g).score i ∧ (row g).score i ≤ 1000
instance (g : Good) (i : Bool) : Decidable (fits g i) := by unfold fits; infer_instance
def facts (g : Good) :=
  lab g ∈ labs ∧ 0 ≤ lab g ∧ lab g ≤ 16 ∧ row g ∈ bucket (lab g) ∧
    fits g true ∧ fits g false
instance (g : Good) : Decidable (facts g) := by unfold facts; infer_instance

theorem data : ((range 174).all fun g => decide (facts g)) = true := by decide

theorem info {g : Good} (hg : g < 174) : facts g :=
  of_decide_eq_true (List.all_eq_true.mp data _ (mem_range.mpr hg))

theorem label_total : worth lab (List.range 174) = 19*58 := by decide
theorem fits_at (i : Bool) {g : Good} (hg : g < 174) : fits g i := by
  cases i
  · exact (info hg).2.2.2.2.2
  · exact (info hg).2.2.2.2.1

def score (i : Bool) (g : Good) := (row g).score i

theorem facts_bundle (l : Bundle) (i : Bool) (h : ∀ g ∈ l, g < 174) :
    0 ≤ worth lab l ∧ worth lab l ≤ 16*(l.length:ℤ) ∧
    worth (score i) l ≤ 1000*(l.length:ℤ) ∧
    worth (group i) l = 400000*(l.length:ℤ) +
      4000*(3*worth lab l-19*l.length) + 3*worth (score i) l := by
  unfold score
  induction l with
  | nil => simp [worth]
  | cons g l ih =>
    obtain ⟨hg,hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨_,h0,h1,_⟩ := info hg
    obtain ⟨he,_,hs⟩ := fits_at i hg
    have := ih hl
    simp only [worth,length_cons,Nat.cast_add,Nat.cast_one,base] at he ⊢
    omega

theorem shape (l : Bundle) (i : Bool) (h : validBundle 174 l = true)
    (ha : FiftyEight.unit ≤ worth (group i) l) : Shape lab l := by
  have := facts_bundle l i (valid_mem h).2
  unfold FiftyEight.unit at ha
  unfold Shape
  omega

def triples : List (ℤ × ℤ × ℤ) :=
  [(14,5,0),(11,8,0),(12,5,2),(10,8,1),(16,2,1)]

def zlab (s : Bool) : ℤ := if s then 14 else 11

def allowed (s : Bool) (a c : ℤ) :=
  if a = zlab s then (bucket c).filter (fun r => !r.best) else bucket c

theorem table (s i : Bool) :
    (triples.all fun t => checkForm s i (bucket t.1) (bucket t.2.1)
      (allowed s t.1 t.2.2)) = true := by
  cases s <;> cases i <;> decide

theorem view (l : Bundle) (h : validBundle 174 l = true) (hp : Proper lab l) :
    ∃ x y z, l.Perm [x,y,z] ∧ (lab x,lab y,lab z) ∈ triples := by
  obtain ⟨hl,hw⟩ := hp
  have hh : forms (l.map lab) := by
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
    have hv := (valid_mem h).2
    have h1 := List.all_eq_true.mp form_check _ (info (hv a (by simp))).1
    have h2 := List.all_eq_true.mp h1 _ (info (hv b (by simp))).1
    have h3 := List.all_eq_true.mp h2 _ (info (hv c (by simp))).1
    apply of_decide_eq_true h3
    simpa [worth,add_assoc] using hw
  suffices ∃ a b c, (l.map lab).Perm [a,b,c] ∧ (a,b,c) ∈ triples by
    obtain ⟨a,b,c,he,ht⟩ := this
    obtain ⟨p,hs,hm⟩ := map_lift lab l _ he
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (hs.length_eq.trans hl)
    simp only [map_cons,map_nil,cons.injEq,and_true] at hm
    obtain ⟨rfl,rfl,rfl⟩ := hm
    exact ⟨x,y,z,hs.symm,ht⟩
  rcases hh with h|h|h|h|h <;> exact ⟨_,_,_,h,by decide⟩

end MMS.Finite
