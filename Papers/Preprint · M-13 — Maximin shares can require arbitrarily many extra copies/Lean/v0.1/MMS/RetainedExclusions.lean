import MMS.RetainedHigh

namespace MMS

variable {I : Good → Item} {b : Bundle}

def ZPrefix (s : Bool) (j : ℕ) : Item → Prop
  | .z t r => t=s ∧ ZInPrefix j r.1
  | _ => False

def FirstPrefix (s : Bool) (j : ℕ) : Item → Prop
  | .z t r => t=s ∧ ZInPrefix j r.1
  | .y t k => t=s ∧ k<j
  | _ => False

def SecondPrefix (s : Bool) (j : ℕ) : Item → Prop
  | .z t r => t=s ∧ ZInPrefix j r.1
  | .y t k => t=s ∧ k≤j
  | _ => False

def XEarlier (s : Bool) (j : ℕ) : Item → Prop
  | .x t x => t=s ∧ Earlier j x
  | _ => False

def XPlus (s : Bool) (j : ℕ) (z : Item) : Prop := z = .x s (.ix j true)
def XMinus (s : Bool) (j : ℕ) (z : Item) : Prop := z = .x s (.ix j false)

def Uses (I : Good → Item) (pred : Item → Prop) (g : Option Good) : Prop :=
  ∃ x, g = some x ∧ pred (I x)

private theorem bound_of_prefix (A : Frame) (r : Slot) (j : ℕ)
    (h : ZInPrefix j r) (hv : r.valid A) : Slot.bound A r ≤ A.base j := by
  cases r with
  | leaf u =>
    have hBase := A.base_min j
    simp only [Slot.bound] at hv ⊢
    omega
  | mid k u =>
    have hBase := A.base_min j
    simp only [Slot.bound] at hv ⊢
    have hm := Nat.pow_lt_pow_right A.bpos (show k < A.h from hv.1)
    omega
  | top => contradiction
  | index k =>
    change k ≤ j at h
    rcases lt_or_eq_of_le h with h | rfl
    · have hg := A.base_gap h
      simp only [Slot.bound]
      omega
    · exact le_rfl

private theorem current_partner (j : ℕ) (x : X) (he : ¬ Earlier j x) (hl : ¬ Later j x) :
    ∃ p : Bool, x = .ix j p := by
  cases x with
  | small x => exact (he trivial).elim
  | large => exact (hl trivial).elim
  | ix k p =>
    change ¬ k<j at he
    change ¬ j<k at hl
    exact ⟨p,by rw [show k=j by omega]⟩

private theorem score_of_roles (A : Frame) (a : Bool) (I : Good → Item)
    (b : Bundle) (x y z : Good) (hp : b.Perm [x,y,z])
    (h : 0 ≤ tot (b.map I) (Item.score A a)) :
    0 ≤ (I x).score A a+(I y).score A a+(I z).score A a := by
  have hperm := tperm (hp.map I) (Item.score A a)
  rw [hperm] at h
  simpa [tot,add_assoc] using h

/-- Excluding earlier partners and best reductions from the first
prefix forces a Z plus-triple in the designated recipient group. -/
theorem first_prefix_forced (A : Frame) (s a : Bool) (j : ℕ) (hj : j < A.R)
    (r : Roles I b) (hv : ∀ g ∈ b, (I g).valid A)
    (hs : 0 ≤ tot (b.map I) (Item.score A a))
    (hp : FirstPrefix s j (I r.high))
    (he : ¬ Uses I (XEarlier s j) r.xPartner)
    (hbest : ¬ Uses I (fun t => t = .boost .best) r.dPartner) :
    a = s ∧ ZPrefix s j (I r.high) ∧ Uses I (XPlus s j) r.xPartner := by
  cases r with
  | z h x g t row xx dd perm hh hx hg =>
    rw [Roles.high,hh] at hp
    obtain ⟨rfl,hrow⟩ := hp
    have hr := hv h (perm.mem_iff.mpr (by simp))
    rw [hh] at hr
    have hd := hv g (perm.mem_iff.mpr (by simp))
    rw [hg] at hd
    have hScore := score_of_roles A a I b h x g perm hs
    rw [hh,hx,hg] at hScore
    have hnot : dd ≠ .best := fun h => hbest ⟨g,rfl,hg.trans (congrArg Item.boost h)⟩
    have hEarlier : ¬ Earlier j xx := fun h => he ⟨x,rfl,by simp [hx,XEarlier,h]⟩
    have hl := z_prefix_excludes_later A s a j row xx dd hj hr hd hnot (bound_of_prefix A _ _ hrow hr) hScore
    obtain ⟨k,rfl⟩ := current_partner j xx hEarlier hl
    obtain ⟨rfl,ha⟩ := z_current_plus A s a k j row dd hr hd hnot (bound_of_prefix A _ _ hrow hr) hScore
    exact ⟨ha.symm,by simp [Roles.high,hh,ZPrefix,hrow],x,rfl,by simp [hx,XPlus]⟩
  | y h x g t k xx pref perm hh hx hg =>
    rw [Roles.high,hh] at hp
    obtain ⟨rfl,hk⟩ := hp
    have hScore := score_of_roles A a I b h x g perm hs
    rw [hh,hx,hg] at hScore
    have hEarlier : ¬ Earlier j xx := fun h => he ⟨x,rfl,by simp [hx,XEarlier,h]⟩
    have hl := y_prefix_excludes_later A s a pref j k xx hj hk.le hScore
    obtain ⟨k',rfl⟩ := current_partner j xx hEarlier hl
    exact (y_earlier_excludes_current A s a pref k' j k hk hScore).elim
  | w h x g p q perm hh hx hg =>
    simp [Roles.high,hh,FirstPrefix] at hp

/-- The second prefix and the additional plus exclusion force a
current Y minus-triple with its preferred good in the same group. -/
theorem second_prefix_forced (A : Frame) (s a : Bool) (j : ℕ) (hj : j < A.R)
    (r : Roles I b) (hv : ∀ g ∈ b, (I g).valid A)
    (hs : 0 ≤ tot (b.map I) (Item.score A a))
    (hp : SecondPrefix s j (I r.high))
    (he : ¬ Uses I (XEarlier s j) r.xPartner)
    (hbest : ¬ Uses I (fun t => t = .boost .best) r.dPartner)
    (hplus : ¬ Uses I (XPlus s j) r.xPartner) :
    a = s ∧ I r.high = .y s j ∧ Uses I (XMinus s j) r.xPartner ∧
      Uses I (fun t => t = .p s true) (r.pPartner s) := by
  cases r with
  | z h x g t row xx dd perm hh hx hg =>
    have hp' : FirstPrefix s j (I (Roles.z h x g t row xx dd perm hh hx hg).high) := hp
    exact (hplus (first_prefix_forced A s a j hj
      (Roles.z h x g t row xx dd perm hh hx hg) hv hs hp' he hbest).2.2).elim
  | y h x g t k xx pref perm hh hx hg =>
    rw [Roles.high,hh] at hp
    obtain ⟨rfl,hk⟩ := hp
    have hScore := score_of_roles A a I b h x g perm hs
    rw [hh,hx,hg] at hScore
    have hl := y_prefix_excludes_later A s a pref j k xx hj hk hScore
    have hEarly : ¬ Earlier j xx := fun h => he ⟨x,rfl,by simp [hx,XEarlier,h]⟩
    obtain ⟨flag,rfl⟩ := current_partner j xx hEarly hl
    have hcurrent : k = j := by
      by_contra hn
      exact y_earlier_excludes_current A s a pref flag j k (lt_of_le_of_ne hk hn) hScore
    subst k
    have hflag : flag = false := by
      cases flag
      · rfl
      · exact (hplus ⟨x,rfl,hx⟩).elim
    subst flag
    obtain ⟨ha,rfl⟩ := y_current_minus A s a pref j hScore
    exact ⟨ha.symm,hh,⟨x,rfl,hx⟩,⟨g,by simp [Roles.pPartner],hg⟩⟩
  | w h x g p q perm hh hx hg =>
    simp [Roles.high,hh,SecondPrefix] at hp

/-- Every W triple given to the other recipient group charges one
of the same preferred goods charged by the counted Y triples. -/
theorem other_W_uses_preferred (A : Frame) (s a : Bool) (r : Roles I b)
    (hd : s ≠ a) (hs : 0 ≤ tot (b.map I) (Item.score A a))
    (hw : I r.high = .w) :
    Uses I (fun x => x = .p s true) (r.pPartner s) := by
  cases r with
  | z h x g t row xx dd perm hh hx hg =>
    simp [Roles.high,hh] at hw
  | y h x g t k xx pref perm hh hx hg =>
    simp [Roles.high,hh] at hw
  | w h x g p q perm hh hx hg =>
    have hScore := score_of_roles A a I b h x g perm hs
    rw [hh,hx,hg] at hScore
    have h := w_other_requires_preferred A s a p q hd hScore
    cases s
    · exact ⟨g,rfl,by simpa [h] using hg⟩
    · exact ⟨x,rfl,by simpa [h] using hx⟩

end MMS
