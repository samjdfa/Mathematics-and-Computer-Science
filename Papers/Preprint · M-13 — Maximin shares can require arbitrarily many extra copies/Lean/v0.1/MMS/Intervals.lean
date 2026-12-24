import MMS.Growth

/-!
# From competing trees to numerical crossings (Section 7)
We work in integer units. The whole frame has width B^h and the
leaves have width one. The root requirement can be taken larger
than the frame. All non-root intervals lie strictly within it.
-/
namespace MMS.Trees
open Finset
open scoped Classical
noncomputable section

def digitBound (h : ℕ) (T : Forest) :=
  T.sup (fun x => (range h).sup fun j => x j)

def radix (h : ℕ) (T U : Forest) := 2*(digitBound h T + digitBound h U)+4

def Bounded (h B : ℕ) (T : Forest) :=
  2 ≤ B ∧ ∀ x ∈ T, ∀ j < h, 2*x j + 3 < B

theorem radix_ok (h : ℕ) (T U : Forest) :
    Bounded h (radix h T U) T ∧ Bounded h (radix h T U) U := by
  have ha : ∀ V : Forest, ∀ x ∈ V, ∀ j < h, x j ≤ digitBound h V := by
    intro V x hx j hj
    exact (le_sup (f := x) (mem_range.mpr hj)).trans
      (le_sup (f := fun y : Trace => (range h).sup y) hx)
  unfold radix
  constructor
  · exact ⟨by omega, fun x hx j hj => by have := ha T x hx j hj; omega⟩
  · exact ⟨by omega, fun x hx j hj => by have := ha U x hx j hj; omega⟩

def width (h B k : ℕ) := B^(h-k)
def addr (h B : ℕ) (x : Trace) : ℕ → ℕ
  | 0 => 0
  | j+1 => addr h B x j + (2*x j+2)*width h B (j+1)
def point (h B : ℕ) (x : Trace) := addr h B x h

theorem widths {h B k : ℕ} (hk : k < h) :
    width h B k = B*width h B (k+1) := by
  unfold width
  rw [show h-k = h-(k+1)+1 by omega, pow_succ, Nat.mul_comm]

theorem nesting {h B : ℕ} {T : Forest} (hb : Bounded h B T)
    {x : Trace} (hx : x ∈ T) {k : ℕ} (hk : k < h) :
    addr h B x k < addr h B x (k+1) ∧
    addr h B x (k+1) + width h B (k+1) < addr h B x k + width h B k := by
  have hp : 0 < width h B (k+1) := Nat.pow_pos (by have := hb.1; omega)
  have h1 := Nat.mul_lt_mul_of_pos_right (hb.2 x hx k hk) hp
  have h2 : 0 < (2*x k+2)*width h B (k+1) := Nat.mul_pos (by omega) hp
  rw [widths hk, addr]
  rw [show 2*x k+3 = (2*x k+2)+1 by omega, Nat.add_mul, one_mul] at h1
  omega

theorem inside {h B : ℕ} {T : Forest} (hb : Bounded h B T)
    {x : Trace} (hx : x ∈ T) {j k : ℕ} (hj : j ≤ k) (hk : k ≤ h) :
    addr h B x j ≤ addr h B x k ∧
      addr h B x k + width h B k ≤ addr h B x j + width h B j := by
  induction k, hj using Nat.le_induction with
  | base => simp
  | succ k hj ih =>
    have hh := ih (by omega)
    have hn := nesting hb hx (show k < h by omega)
    omega

theorem point_in {h B : ℕ} {T : Forest} (hb : Bounded h B T)
    {x : Trace} (hx : x ∈ T) {k : ℕ} (hk : k ≤ h) :
    addr h B x k ≤ point h B x ∧ point h B x < addr h B x k + width h B k := by
  have hh := inside hb hx hk le_rfl
  have he : width h B h = 1 := by simp [width]
  unfold point
  omega

theorem endpoints {h B : ℕ} {T : Forest} (hb : Bounded h B T)
    {x : Trace} (hx : x ∈ T) {k : ℕ} (hk : k < h) :
    0 < addr h B x (k+1) ∧
    addr h B x (k+1) + width h B (k+1) < B^h := by
  have hn := nesting hb hx hk
  have hh := inside hb hx (Nat.zero_le k) hk.le
  simp only [addr, width, Nat.sub_zero] at hh
  unfold width at *
  omega

theorem addr_eq {h B : ℕ} {T : Forest} (ht : Tree h T)
    {x y : Trace} (hx : x ∈ T) (hy : y ∈ T)
    {k : ℕ} (hk : k < h) (he : x k = y k) :
    addr h B x (k+1) = addr h B y (k+1) := by
  suffices ∀ j ≤ k+1, addr h B x j = addr h B y j from this _ le_rfl
  intro j
  induction j with
  | zero => simp [addr]
  | succ j ih =>
    intro hj
    rw [addr, addr, ih (by omega), ht.2 x hx y hy k hk he j (by omega)]

theorem separate {h B : ℕ} {T : Forest} (ht : Tree h T) (hb : Bounded h B T)
    {x y : Trace} (hx : x ∈ T) (hy : y ∈ T) {k : ℕ}
    (hk : k < h) (hne : x k ≠ y k) :
    let w := width h B (k+1)
    addr h B x (k+1) + w + w ≤ addr h B y (k+1) ∨
    addr h B y (k+1) + w + w ≤ addr h B x (k+1) := by
  have hpos : 0 < width h B (k+1) := Nat.pow_pos (by have := hb.1; omega)
  have hw : width h B (k+1) ≤ width h B k := by
    rw [widths hk]
    simpa using Nat.mul_le_mul_right (width h B (k+1)) (show 1 ≤ B by have := hb.1; omega)
  have step : ∀ j ≤ k, x j ≠ y j →
      addr h B x (j+1) + width h B (j+1) + width h B (j+1) ≤ addr h B y (j+1) ∨
      addr h B y (j+1) + width h B (j+1) + width h B (j+1) ≤ addr h B x (j+1) := by
    intro j
    induction j with
    | zero =>
      intro _ h0
      simp only [addr]
      rcases lt_or_gt_of_ne h0 with hxy | hxy
      · left
        have hh := Nat.mul_le_mul_right (width h B (0+1))
          (show 2*x 0+2+2 ≤ 2*y 0+2 by omega)
        rw [Nat.add_mul (2*x 0+2) 2] at hh
        omega
      · right
        have hh := Nat.mul_le_mul_right (width h B (0+1))
          (show 2*y 0+2+2 ≤ 2*x 0+2 by omega)
        rw [Nat.add_mul (2*y 0+2) 2] at hh
        omega
    | succ j ih =>
      intro hle hne'
      by_cases he : addr h B x (j+1) = addr h B y (j+1)
      · simp only [addr] at he ⊢
        rw [he]
        rcases lt_or_gt_of_ne hne' with hxy|hxy
        · left
          have hh := Nat.mul_le_mul_right (width h B (j+1+1))
            (show 2*x (j+1)+2+2 ≤ 2*y (j+1)+2 by omega)
          rw [Nat.add_mul (2*x (j+1)+2) 2] at hh
          omega
        · right
          have hh := Nat.mul_le_mul_right (width h B (j+1+1))
            (show 2*y (j+1)+2+2 ≤ 2*x (j+1)+2 by omega)
          rw [Nat.add_mul (2*y (j+1)+2) 2] at hh
          omega
      · have hn := nesting hb hx (show j+1 < h by omega)
        have hn' := nesting hb hy (show j+1 < h by omega)
        have hh : width h B (j+1+1) ≤ width h B (j+1) := by
          rw [widths (show j+1 < h by omega)]
          simpa using Nat.mul_le_mul_right (width h B (j+1+1)) (show 1 ≤ B by have := hb.1; omega)
        have hprev := ih (by omega)
        have hdisc : x j ≠ y j := by
          intro he'
          exact he (addr_eq ht hx hy (by omega) he')
        rcases hprev hdisc with hleft|hright
        · left; omega
        · right; omega
  exact step k le_rfl hne

def Cross (h B k r u : ℕ) := u < r ∧ r ≤ u + width h B (k+1)

-- Every reduced requirement crossing at least one leaf point can
-- be charged to one vertex, regardless of the origin of the requirement.
def charged (h B : ℕ) (T : Forest) (M : Marks) (k : ℕ) : Finset ℕ :=
  (T.filter fun x => ∃ r ∈ M k, Cross h B k r (point h B x)).image fun x => x k

theorem charged_bound {h B : ℕ} {T : Forest} (ht : Tree h T) (hb : Bounded h B T)
    (M : Marks) (k : ℕ) (hk : k < h) :
    (charged h B T M k).card ≤ (M k).card := by
  let S := charged h B T M k
  have witnesses : ∀ i : ℕ, i ∈ S → ∃ r ∈ M k,
      ∃ x ∈ T, x k = i ∧ Cross h B k r (point h B x) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨hx,r,hr,hc⟩ := mem_filter.mp hx
    exact ⟨r,hr,x,hx,rfl,hc⟩
  let pick := fun i => if hi : i ∈ S then Classical.choose (witnesses i hi) else 0
  have spec : ∀ i ∈ S, pick i ∈ M k ∧
      ∃ x ∈ T, x k = i ∧ Cross h B k (pick i) (point h B x) := by
    intro i hi
    simp only [pick, dif_pos hi]
    exact Classical.choose_spec (witnesses i hi)
  apply card_le_card_of_injOn pick (fun i hi => (spec i hi).1)
  intro i hi j hj he
  obtain ⟨x,hx,rfl,hcx⟩ := (spec i hi).2
  obtain ⟨y,hy,rfl,hcy⟩ := (spec j hj).2
  by_contra hne
  have ha := point_in hb hx (show k+1 ≤ h by omega)
  have hc := point_in hb hy (show k+1 ≤ h by omega)
  unfold Cross at hcx hcy
  have hsep := separate ht hb hx hy hk hne
  dsimp only at hsep
  omega

def Missed (h B : ℕ) (T : Forest) (M : Marks) : Prop :=
  ∃ x ∈ T, ∀ k < h, ∀ r ∈ M k, ¬ Cross h B k r (point h B x)

theorem missed_of_avoid {h B : ℕ} {T : Forest} {M : Marks}
    (ha : ∃ x ∈ T, Avoids h x (charged h B T M)) : Missed h B T M := by
  obtain ⟨x,hx,hh⟩ := ha
  exact ⟨x,hx,fun k hk r hr hc => hh k hk (mem_image.mpr
    ⟨x, mem_filter.mpr ⟨hx,r,hr,hc⟩,rfl⟩)⟩

theorem missed_threshold {d : ℕ} (P : Pair d) (M N : Marks)
    (h : Shared P.h P.q M N) :
    let B := radix P.h P.T P.U
    Missed P.h B P.T M ∨ Missed P.h B P.U N := by
  intro B
  obtain ⟨hb,hb'⟩ := radix_ok P.h P.T P.U
  have hh : Shared P.h P.q (charged P.h B P.T M) (charged P.h B P.U N) :=
    fun k hk => (Nat.add_le_add (charged_bound P.first hb M k hk)
      (charged_bound P.second hb' N k hk)).trans (h k hk)
  exact (P.conflict _ _ hh).imp missed_of_avoid missed_of_avoid

end
end MMS.Trees
