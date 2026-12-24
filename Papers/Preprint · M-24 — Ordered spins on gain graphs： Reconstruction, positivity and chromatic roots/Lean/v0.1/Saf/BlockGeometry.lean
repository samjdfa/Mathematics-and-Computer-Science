import Saf.NegativeTestLimits

namespace Saf.Articulation

variable {X Y E F G : Type*} [Group G] [DecidableEq Y]

theorem rightIn_injective (x : X) (y : Y) : Function.Injective (rightIn x y) := by
  intro u v h
  by_cases hu : u=y <;> by_cases hv : v=y
  · exact hu.trans hv.symm
  · simp [rightIn,hu,hv] at h
  · simp [rightIn,hu,hv] at h
  · exact congrArg Subtype.val (Sum.inr.inj (by simpa [rightIn,hu,hv] using h))

private theorem sides_intersect (x : X) (y : Y) {u : X} {v : Y}
    (h : Sum.inl u=rightIn x y v) : u=x ∧ v=y := by
  by_cases hv : v=y
  · exact ⟨Sum.inl.inj (by simpa [rightIn,hv] using h),hv⟩
  · simp [rightIn,hv] at h

theorem glue_connected (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (hD : Connected D) (hH : Connected H) : Connected (glue x y D H) := by
  let S := componentSetoid (glue x y D H) Set.univ
  have hRoot (v : Join X Y y) : S.r (.inl x) v := by
    cases v with
    | inl v => exact component_map Sum.inl Sum.inl (fun _ _ => trivial)
        (fun _ => rfl) (fun _ => rfl) (hD x v)
    | inr v =>
      have he := component_map (rightIn x y) Sum.inr
        (D := H) (H := glue x y D H) (K := Set.univ)
        (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl) (hH y v.val)
      simpa [rightIn,v.property] using he
  exact fun u v => S.iseqv.trans (S.iseqv.symm (hRoot u)) (hRoot v)

theorem glue_simple [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
    (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (hD : Scalar.SimpleArcs D) (hH : Scalar.SimpleArcs H)
    (hLoop : ∀ e, D.tail e≠D.head e) : Scalar.SimpleArcs (glue x y D H) := by
  rintro (a|a) (b|b) ht hh
  · exact congrArg Sum.inl (hD a b (Sum.inl.inj ht) (Sum.inl.inj hh))
  · exact (hLoop a ((sides_intersect x y ht).1.trans (sides_intersect x y hh).1.symm)).elim
  · exact (hLoop b ((sides_intersect x y ht.symm).1.trans (sides_intersect x y hh.symm).1.symm)).elim
  · exact congrArg Sum.inr (hH a b (rightIn_injective x y ht) (rightIn_injective x y hh))

def RisingRank (D : GainDigraph X E G) (rank : X → ℤ) : Prop :=
  ∀ e, rank (D.tail e)<rank (D.head e)

def glueRank (x : X) (y : Y) (π : X → ℤ) (ρ : Y → ℤ) : Join X Y y → ℤ :=
  joinFunction π (fun v => π x+(ρ v-ρ y))

theorem rising_glueRank (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (π : X → ℤ) (ρ : Y → ℤ) (hπ : RisingRank D π) (hρ : RisingRank H ρ) :
    RisingRank (glue x y D H) (glueRank x y π ρ) := by
  rintro (e|e)
  · exact hπ e
  · have h (v : Y) : glueRank x y π ρ (rightIn x y v)=π x+(ρ v-ρ y) :=
      joinFunction_right _ _ (by simp) v
    change glueRank x y π ρ (rightIn x y (H.tail e))<
      glueRank x y π ρ (rightIn x y (H.head e))
    rw [h,h]
    have hlt := hρ e
    omega

def ProperColor (D : GainDigraph X E G) (paint : X → Bool) : Prop :=
  ∀ e, paint (D.tail e)≠paint (D.head e)

def glueColor (x : X) (y : Y) (c : X → Bool) (d : Y → Bool) : Join X Y y → Bool :=
  joinFunction c (fun v => if c x=d y then d v else !(d v))

theorem proper_glueColor (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (c : X → Bool) (d : Y → Bool) (hc : ProperColor D c) (hd : ProperColor H d) :
    ProperColor (glue x y D H) (glueColor x y c d) := by
  have hroot : c x=(if c x=d y then d y else !(d y)) := by cases c x <;> cases d y <;> decide
  have h (v : Y) : glueColor x y c d (rightIn x y v)=(if c x=d y then d v else !(d v)) :=
    joinFunction_right _ _ hroot v
  rintro (e|e)
  · exact hc e
  · change glueColor x y c d (rightIn x y (H.tail e))≠glueColor x y c d (rightIn x y (H.head e))
    rw [h,h]
    split
    · exact hd e
    · intro he
      exact hd e (by simpa using congrArg Bool.not he)

def NoAlternate (D : GainDigraph X E G) : Prop :=
  ∀ e g n, 2≤n → ¬ GainWalk D Set.univ (D.tail e) (D.head e) g n

private theorem walk_potential_mono (D : GainDigraph X E G) (π : X → ℤ)
    (hπ : ∀ e, π (D.tail e)≤π (D.head e)) {a b : X} {g : G} {n : ℕ}
    (h : GainWalk D Set.univ a b g n) : π a≤π b := by
  induction h with
  | nil => exact le_rfl
  | cons e _ _ ih => exact (hπ e).trans ih

/-- A walk whose endpoint potentials agree uses only edges on
which the potential is constant. Those edges can be translated
with their original gain and length intact. -/
private theorem walk_retract_constant (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (φ : X → Y) (π : X → ℤ) (hπ : ∀ e, π (D.tail e)≤π (D.head e))
    (he : ∀ e, π (D.tail e)=π (D.head e) →
      ∃ d, H.tail d=φ (D.tail e) ∧ H.head d=φ (D.head e) ∧ H.gain d=D.gain e)
    {a b : X} {g : G} {n : ℕ} (h : GainWalk D Set.univ a b g n) (hEq : π a=π b) :
    GainWalk H Set.univ (φ a) (φ b) g n := by
  induction h with
  | nil => exact .nil _
  | cons e _ hTail ih =>
    have hA := hπ e
    have hB := walk_potential_mono D π hπ hTail
    have hSame : π (D.tail e)=π (D.head e) := le_antisymm hA (hB.trans_eq hEq.symm)
    obtain ⟨d,ht,hh,hg⟩ := he e hSame
    rw [← ht,← hg]
    exact .cons d trivial (hh.symm ▸ ih (hSame.symm.trans hEq))

theorem glue_no_alternate (x : X) (y : Y) (D : GainDigraph X E G) (H : GainDigraph Y F G)
    (hD : NoAlternate D) (hH : NoAlternate H)
    (π : X → ℤ) (ρ : Y → ℤ) (hπ : RisingRank D π) (hρ : RisingRank H ρ) :
    NoAlternate (glue x y D H) := by
  let l := joinFunction (y := y) id (fun _ => x)
  let r := joinFunction (y := y) (fun _ : X => y) id
  let wL := glueRank x y (fun _ => 0) ρ
  let wR := glueRank x y π (fun _ => 0)
  have hRL (v : Y) : wL (rightIn x y v)=ρ v-ρ y := by
    simpa [wL,glueRank] using
      (joinFunction_right (fun _ : X => (0:ℤ)) (fun v => (0:ℤ)+(ρ v-ρ y)) (by simp) v)
  have hRR (v : Y) : wR (rightIn x y v)=π x := by
    simpa [wR,glueRank] using
      (joinFunction_right π (fun _ : Y => π x+((0:ℤ)-0)) (by simp) v)
  have hRRight (v : Y) : r (rightIn x y v)=v := joinFunction_right _ _ rfl v
  have hMonoL (e) : wL ((glue x y D H).tail e)≤wL ((glue x y D H).head e) := by
    cases e with
    | inl => exact le_rfl
    | inr e =>
      change wL (rightIn x y (H.tail e))≤wL (rightIn x y (H.head e))
      rw [hRL,hRL]
      exact sub_le_sub_right (hρ e).le _
  have hMonoR (e) : wR ((glue x y D H).tail e)≤wR ((glue x y D H).head e) := by
    cases e with
    | inl e => exact (hπ e).le
    | inr e =>
      change wR (rightIn x y (H.tail e))≤wR (rightIn x y (H.head e))
      rw [hRR,hRR]
  rintro (e|e) g n hn hw
  · apply hD e g n hn
    exact walk_retract_constant (glue x y D H) D l wL hMonoL
      (by
        rintro (j|j) hj
        · exact ⟨j,rfl,rfl,rfl⟩
        · change wL (rightIn x y (H.tail j))=wL (rightIn x y (H.head j)) at hj
          rw [hRL,hRL] at hj
          have hh := hρ j
          omega) hw rfl
  · apply hH e g n hn
    have hw' := walk_retract_constant (glue x y D H) H r wR hMonoR
      (by
        rintro (j|j) hj
        · have hh := hπ j
          change π (D.tail j)=π (D.head j) at hj
          omega
        · exact ⟨j,(hRRight _).symm,(hRRight _).symm,rfl⟩) hw
      (show wR (rightIn x y (H.tail e))=wR (rightIn x y (H.head e)) by rw [hRR,hRR])
    simpa [glue,hRRight] using hw'

end Saf.Articulation
