import Saf.GroupedFormula

namespace Saf

variable {V E G : Type*} [Group G]

/-- We use the source side of a directed cut. A cut has at least one
crossing arc, and every such arc points out of the source side. -/
def DirectedCut (D : GainDigraph V E G) (U : Set V) : Prop :=
  (∃ e, D.tail e ∈ U ∧ D.head e ∉ U) ∧
    ∀ e, D.head e ∈ U → D.tail e ∈ U

def Dijoin (D : GainDigraph V E G) (A : Set E) : Prop :=
  ∀ U : Set V, DirectedCut D U → ∃ e ∈ A, D.tail e ∈ U ∧ D.head e ∉ U

def Connected (D : GainDigraph V E G) : Prop :=
  ∀ x y, (componentSetoid D Set.univ).r x y

private theorem cut_forward (D : GainDigraph V E G) (A : Set E) (U : Set V)
    (hc : DirectedCut D U)
    (ha : ¬ ∃ e ∈ A, D.tail e ∈ U ∧ D.head e ∉ U)
    {x y : V} (h : LevelReach D A x y) : y ∈ U → x ∈ U := by
  induction h with
  | refl => exact id
  | tail _ he ih =>
    intro hy
    apply ih
    rcases he with ⟨e,_,rfl,rfl⟩ | ⟨e,he,rfl,rfl⟩
    · exact hc.2 e hy
    · by_contra hn
      exact ha ⟨e,he,hy,hn⟩

/-- A selected set meets every directed cut iff allowing its arcs to
be traversed backwards makes the digraph strongly connected. -/
theorem dijoin_iff_strong (D : GainDigraph V E G) (A : Set E) (hcon : Connected D) :
    Dijoin D A ↔ ∀ x y, LevelReach D A x y := by
  classical
  constructor
  · intro hd x y
    by_contra hxy
    let U : Set V := {v | ¬ LevelReach D A x v}
    have hsource (e : E) (he : D.head e ∈ U) : D.tail e ∈ U := by
      intro h
      exact he (.tail h (Or.inl ⟨e,trivial,rfl,rfl⟩))
    have hcross : ∃ e, D.tail e ∈ U ∧ D.head e ∉ U := by
      by_contra H
      have ht : Ties D Set.univ (fun v => decide (v ∈ U)) := by
        intro e _
        by_cases h : D.tail e ∈ U
        · have h' : D.head e ∈ U := by by_contra hn; exact H ⟨e,h,hn⟩
          simp [h,h']
        · have h' : D.head e ∉ U := fun he => h (hsource e he)
          simp [h,h']
      have he := ht.component_constant (hcon x y)
      have hx : x ∉ U := fun h => h .refl
      have hy : y ∈ U := hxy
      simp [hx,hy] at he
    obtain ⟨e,ha,he,hn⟩ := hd U ⟨hcross,hsource⟩
    obtain h : LevelReach D A x (D.head e) := of_not_not hn
    exact he (.tail h (Or.inr ⟨e,ha,rfl,rfl⟩))
  · intro hs U hc
    by_contra h
    obtain ⟨e,ht,hh⟩ := hc.1
    exact hh (cut_forward D A U hc h (hs (D.head e) (D.tail e)) ht)

theorem dijoin_iff_level_singleton (D : GainDigraph V E G) (A : Set E) (hcon : Connected D) :
    Dijoin D A ↔ Subsingleton (LevelQuotient D A) := by
  rw [dijoin_iff_strong D A hcon]
  constructor
  · intro h
    refine ⟨?_⟩
    intro x y
    refine Quotient.inductionOn₂ x y (fun x y => ?_)
    exact Quotient.sound ⟨h x y,h y x⟩
  · intro h x y
    have he : (Quotient.mk (levelSetoid D A) x) = Quotient.mk (levelSetoid D A) y :=
      @Subsingleton.elim _ h _ _
    exact (Quotient.exact he).1

/-- A connected contraction quotient with more than one point has a
strict comparable pair, already along a projected original arc. -/
theorem non_dijoin_strict_pair (D : GainDigraph V E G) (A : Set E) (hcon : Connected D)
    (h : ¬ Dijoin D A) :
    ∃ x y : LevelQuotient D A, x < y := by
  classical
  let q : V → LevelQuotient D A := Quotient.mk _
  by_contra H
  have ht : Ties D Set.univ q := by
    intro e _
    have hle : q (D.tail e) ≤ q (D.head e) :=
      Relation.ReflTransGen.single (Or.inl ⟨e,trivial,rfl,rfl⟩)
    by_contra hn
    exact H ⟨_,_,lt_of_le_of_ne hle hn⟩
  apply h
  apply (dijoin_iff_level_singleton D A hcon).mpr
  refine ⟨?_⟩
  intro x y
  exact Quotient.inductionOn₂ x y (fun a b => ht.component_constant (hcon a b))

/-- Signed strict one-level count, the expression at minus one supplied
by order-polynomial reciprocity. -/
noncomputable def signedStrictOne [Fintype V] (D : GainDigraph V E G) (A : Set E) : ℤ :=
  (-1 : ℤ)^Fintype.card (LevelQuotient D A) *
    (Nat.card {f : LevelQuotient D A → Fin 1 // StrictMono f} : ℤ)

/-- The evaluation retained by reciprocity is -1 exactly on dijoins
of a connected input, and zero otherwise. -/
theorem signed_strict_one_dijoin [Fintype V] [Nonempty V] (D : GainDigraph V E G)
    (A : Set E) (hcon : Connected D) :
    signedStrictOne D A = if h : Dijoin D A then -1 else 0 := by
  classical
  unfold signedStrictOne
  by_cases h : Dijoin D A
  · rw [dif_pos h]
    letI : Subsingleton (LevelQuotient D A) := (dijoin_iff_level_singleton D A hcon).mp h
    letI : Nonempty (LevelQuotient D A) := ⟨Quotient.mk _ (Classical.choice inferInstance)⟩
    have hc : Fintype.card (LevelQuotient D A) = 1 := Fintype.card_unique
    have hf : Nonempty {f : LevelQuotient D A → Fin 1 // StrictMono f} :=
      ⟨⟨fun _ => 0,by intro a b hab; exact (hab.ne (Subsingleton.elim a b)).elim⟩⟩
    letI : Unique {f : LevelQuotient D A → Fin 1 // StrictMono f} :=
      ⟨Classical.choice hf, fun x => Subtype.ext (funext (fun _ => Subsingleton.elim _ _))⟩
    simp [hc]
  · rw [dif_neg h]
    obtain ⟨x,y,hxy⟩ := non_dijoin_strict_pair D A hcon h
    letI : IsEmpty {f : LevelQuotient D A → Fin 1 // StrictMono f} :=
      ⟨fun f => (f.property hxy).ne (Subsingleton.elim _ _)⟩
    simp

end Saf
