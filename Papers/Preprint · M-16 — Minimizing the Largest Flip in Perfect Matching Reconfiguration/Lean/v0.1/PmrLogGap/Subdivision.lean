import PmrLogGap.Local
import PmrLogGap.Claims

namespace PmrLogGap.Subdivision

variable {E V : Type*}

/-- The source edges have distinct endpoints. Their chains have n+3
links, numbered from the source tail toward the source head. -/
structure Source (E V : Type*) where
  tail : E → V
  head : E → V
  loopless : ∀ e, tail e ≠ head e

abbrev Link (E : Type*) (n : ℕ) := E × Fin (n+3)
abbrev Site (E V : Type*) (n : ℕ) := V ⊕ (E × Fin (n+2))

def left (H : Source E V) {n : ℕ} (i : Link E n) : Site E V n :=
  if hz : i.2.val = 0 then Sum.inl (H.tail i.1)
  else Sum.inr (i.1, ⟨i.2.val-1, by have := i.2.isLt; omega⟩)

def right (H : Source E V) {n : ℕ} (i : Link E n) : Site E V n :=
  if ht : i.2.val = n+2 then Sum.inl (H.head i.1)
  else Sum.inr (i.1, ⟨i.2.val, by have := i.2.isLt; omega⟩)

def Incident (H : Source E V) {n : ℕ} (s : Site E V n) (i : Link E n) : Prop :=
  s = left H i ∨ s = right H i

theorem original_incident (H : Source E V) {n : ℕ} (v : V) (i : Link E n) :
    Incident H (.inl v) i ↔
      (i.2.val = 0 ∧ v = H.tail i.1) ∨ (i.2.val = n+2 ∧ v = H.head i.1) := by
  unfold Incident left right
  split <;> split <;> simp_all

theorem relay_incident (H : Source E V) {n : ℕ} (e : E) (k : Fin (n+2)) (i : Link E n) :
    Incident H (.inr (e,k)) i ↔ e = i.1 ∧ (i.2.val = k.val ∨ i.2.val = k.val+1) := by
  have hk := k.isLt
  have hi := i.2.isLt
  unfold Incident left right
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
  split <;> split <;> simp_all only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff,
    reduceCtorEq, false_or, or_false]
  all_goals
    constructor <;> intro h
    all_goals
      first
      | omega
      | obtain ⟨he,hi'⟩ := h; exact ⟨he, by omega⟩
      | rcases h with ⟨he,h⟩ | ⟨he,h⟩
        exact ⟨he,by omega⟩
        exact ⟨he,by omega⟩

theorem distinct_endpoints (H : Source E V) {n : ℕ} (i : Link E n) : left H i ≠ right H i := by
  unfold left right
  split <;> split
  · omega
  · simp
  · simp
  · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, Fin.ext_iff]
    omega

/-- A link touches at most one original site, and two links of the
same chain cannot share an original site unless they coincide. -/
theorem two_original_incidence (H : Source E V) {n : ℕ} {u v : V} {i : Link E n}
    (hu : Incident H (.inl u) i) (hv : Incident H (.inl v) i) : u = v := by
  rcases (original_incident H u i).mp hu with ⟨hu,h₁⟩ | ⟨hu,h₁⟩ <;>
    rcases (original_incident H v i).mp hv with ⟨hv,h₂⟩ | ⟨hv,h₂⟩
  · exact h₁.trans h₂.symm
  · omega
  · omega
  · exact h₁.trans h₂.symm

theorem two_links_at_original (H : Source E V) {n : ℕ} {v : V} {i j : Link E n}
    (he : i.1 = j.1) (hi : Incident H (.inl v) i) (hj : Incident H (.inl v) j) : i = j := by
  apply Prod.ext he
  apply Fin.ext
  rcases (original_incident H v i).mp hi with ⟨hi,h₁⟩ | ⟨hi,h₁⟩ <;>
    rcases (original_incident H v j).mp hj with ⟨hj,h₂⟩ | ⟨hj,h₂⟩
  · exact hi.trans hj.symm
  · exact (H.loopless i.1 (h₁.symm.trans (h₂.trans (congrArg H.head he).symm))).elim
  · exact (H.loopless i.1 ((congrArg H.tail he).trans (h₂.symm.trans h₁))).elim
  · exact hi.trans hj.symm

/-- Distinct subdivided links meet at most one site. This makes every
nonrung edge in the matching construction have a unique owner. -/
theorem unique_common_site (H : Source E V) {n : ℕ} {i j : Link E n}
    (hij : i ≠ j) {s t : Site E V n}
    (hsi : Incident H s i) (hsj : Incident H s j)
    (hti : Incident H t i) (htj : Incident H t j) : s = t := by
  cases s with
  | inl s =>
    cases t with
    | inl t => exact congrArg Sum.inl (two_original_incidence H hsi hti)
    | inr t =>
      obtain ⟨hi,_⟩ := (relay_incident H t.1 t.2 i).mp hti
      obtain ⟨hj,_⟩ := (relay_incident H t.1 t.2 j).mp htj
      exact (hij (two_links_at_original H (hi.symm.trans hj) hsi hsj)).elim
  | inr s =>
    obtain ⟨he, hi⟩ := (relay_incident H s.1 s.2 i).mp hsi
    obtain ⟨hf, hj⟩ := (relay_incident H s.1 s.2 j).mp hsj
    have hv : i.2.val ≠ j.2.val := fun h => hij (Prod.ext (he.symm.trans hf) (Fin.ext h))
    cases t with
    | inl t => exact (hij (two_links_at_original H (he.symm.trans hf) hti htj)).elim
    | inr t =>
      obtain ⟨hg, hi'⟩ := (relay_incident H t.1 t.2 i).mp hti
      obtain ⟨_, hj'⟩ := (relay_incident H t.1 t.2 j).mp htj
      apply congrArg Sum.inr
      apply Prod.ext (he.trans hg.symm)
      apply Fin.ext
      omega

/-- The port numbering data is separate from the graph: only an
incident link can occur at a port. Label 3 is the private interior. -/
structure Ports (H : Source E V) (n : ℕ) where
  kind : Site E V n → Local.Site
  link : Site E V n → Fin 3 → Option (Link E n)
  incident : ∀ s p i, link s p = some i → Incident H s i

def atLabel {H : Source E V} {n : ℕ} (P : Ports H n) (s : Site E V n)
    (i : Fin 4) : Option (SiteGraph.Vertex (Link E n) (Site E V n)) :=
  if h : i.val < 3 then (P.link s ⟨i.val,h⟩).map Sum.inl else some (.inr s)

def localEdge {H : Source E V} {n : ℕ} (P : Ports H n) (s : Site E V n)
    (x y : SiteGraph.Vertex (Link E n) (Site E V n)) : Prop :=
  ∃ i j : Fin 4, atLabel P s i = some x ∧ atLabel P s j = some y ∧
    (Local.adjMask (P.kind s) i).testBit j.val = true

theorem atLabel_incident {H : Source E V} {n : ℕ} (P : Ports H n)
    (s : Site E V n) (i : Fin 4) (x : SiteGraph.Vertex (Link E n) (Site E V n))
    (hx : atLabel P s i = some x) :
    x.elim (Incident H s) (· = s) := by
  unfold atLabel at hx
  split at hx
  · rename_i hi
    cases hp : P.link s ⟨i.val,hi⟩ with
    | none => simp [hp] at hx
    | some l =>
      simp only [hp, Option.map_some, Option.some.injEq] at hx
      subst x
      exact P.incident s _ l hp
  · simp only [Option.some.injEq] at hx
    subst x
    rfl

def graph {H : Source E V} {n : ℕ} (P : Ports H n) :
    SiteGraph.Graph (Link E n) (Site E V n) where
  incident := Incident H
  localEdge := localEdge P
  local_at := by
    rintro s x y ⟨i,j,hi,hj,_⟩
    exact ⟨atLabel_incident P s i x hi, atLabel_incident P s j y hj⟩
  unique_nonrung := by
    rintro s t x y hn ⟨i,j,hi,hj,_⟩ ⟨k,l,hk,hl,_⟩
    cases x with
    | inr v => exact (atLabel_incident P s i (.inr v) hi).symm.trans
        (atLabel_incident P t k (.inr v) hk)
    | inl x =>
      cases y with
      | inr v => exact (atLabel_incident P s j (.inr v) hj).symm.trans
          (atLabel_incident P t l (.inr v) hl)
      | inl y =>
        have hxy : x ≠ y := fun he => hn ⟨x,rfl,congrArg Sum.inl he.symm⟩
        exact unique_common_site H hxy (atLabel_incident P s i (.inl x) hi)
          (atLabel_incident P s j (.inl y) hj) (atLabel_incident P t k (.inl x) hk)
          (atLabel_incident P t l (.inl y) hl)

def ends {H : Source E V} {n : ℕ} (P : Ports H n) : SiteGraph.Ends (graph P) where
  left := left H
  right := right H
  distinct := distinct_endpoints H
  exactly := fun _ _ => Iff.rfl

theorem interior_label {H : Source E V} {n : ℕ} (P : Ports H n)
    (s : Site E V n) (i : Fin 4) (hi : atLabel P s i = some (.inr s)) : i = 3 := by
  unfold atLabel at hi
  split at hi
  · rename_i h
    cases hp : P.link s ⟨i.val,h⟩ <;> simp [hp] at hi
  · apply Fin.ext
    have := i.isLt
    omega

theorem no_interior_edge {H : Source E V} {n : ℕ} (P : Ports H n) (s : Site E V n) :
    ¬ (graph P).localEdge s (.inr s) (.inr s) := by
  rintro ⟨i,j,hi,hj,h⟩
  rw [interior_label P s i hi, interior_label P s j hj] at h
  have hnone : ∀ c : Local.Site, (Local.adjMask c 3).testBit 3 = false := by decide +kernel
  rw [hnone] at h
  contradiction

end PmrLogGap.Subdivision
