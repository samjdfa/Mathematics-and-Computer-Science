import OrientationPapers.CircuitRay

namespace Papers.RadonSupport

variable {E : Type} [DecidableEq E]

/-- A triangulation of the rational section, represented by its
faces. Positive-coefficient representations are homogeneous;
coordinate zero normalizes their sums to one. -/
structure SectionTriangulation (labels : List E) (C : E → Nat → Int) where
  face : List E → Prop
  distinct : ∀ s, face s → s.Nodup
  inside : ∀ s, face s → ∀ i ∈ s, i ∈ labels
  independent : ∀ s, face s → Independent labels C s
  downward : ∀ s t, face t → s.Nodup → (∀ i ∈ s, i ∈ t) → face s
  intersection : ∀ s t, face s → face t →
    ∀ a b : E → Int, Supported s a → Supported t b →
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      (∀ j, evaluation labels C a j=evaluation labels C b j) → a=b
  covers : ∀ q : Nat → Int, PositiveCone labels C labels q →
    ∃ s, face s ∧ PositiveCone labels C s q

def UsesAll {labels : List E} {C : E → Nat → Int} (T : SectionTriangulation labels C) : Prop :=
  ∀ i ∈ labels, T.face [i]

theorem fan_faces_empty {labels : List E} {C : E → Nat → Int} (nd : labels.Nodup)
    (T : SectionTriangulation labels C) (all : UsesAll T) (s : List E) (hs : T.face s) :
    EmptySimplex labels C s := by
  intro i hi w support pos d dp h
  let v := delta i d
  have vs : Supported [i] v := by
    intro k hk
    have ne : k≠i := fun e => hk (List.mem_singleton.mpr e)
    simp [v,delta,ne]
  have vn (k : E) : 0 ≤ v k := by
    unfold v delta
    split
    · exact dp.le
    · exact le_rfl
  have eq : w=v := T.intersection s [i] hs (all i hi) w v support vs pos vn
    (fun j => (h j).trans (evaluation_single labels nd C i hi d j).symm)
  by_contra no
  have zero := support i no
  rw [eq] at zero
  have : d=0 := by simpa [v,delta] using zero
  omega

/-- Under the Radon circuit condition, every empty simplex must
occur in any full-use triangulation. An interior test is obtained
by summing its vertices, so no topological genericity is needed. -/
theorem empty_simplex_is_face {labels : List E} {C : E → Nat → Int}
    (nd : labels.Nodup) (radon : RadonClosed labels C)
    (T : SectionTriangulation labels C) (all : UsesAll T) (s : List E)
    (sn : s.Nodup) (sub : ∀ i ∈ s, i ∈ labels)
    (ind : Independent labels C s) (empty : EmptySimplex labels C s) :
    T.face s := by
  let a (i : E) : Int := if i ∈ s then 1 else 0
  let q := evaluation labels C a
  have support : Supported s a := by intro i hi; simp [a,hi]
  have lower (i : E) : 0 ≤ a i := by unfold a; split <;> omega
  have inside : PositiveCone labels C labels q := by
    refine ⟨1,a,by omega,fun i hi => support i (fun h => hi (sub i h)),lower,?_⟩
    intro j
    simp [q]
  obtain ⟨t,ht,d,b,dp,bs,bn,be⟩ := T.covers q inside
  let da (i : E) := d*a i
  have das : Supported s da := by intro i hi; simp [da,support i hi]
  have dan (i : E) : 0 ≤ da i := Int.mul_nonneg dp.le (lower i)
  have eq : da=b := empty_intersection labels C nd radon s t sub (T.inside t ht)
    ind (T.independent t ht) empty (fan_faces_empty nd T all t ht) da b das bs dan bn
    (fun j => (scale_evaluation labels C d a j).trans (be j).symm)
  refine T.downward s t ht sn ?_
  intro i hi
  by_contra no
  have h := congrFun eq i
  rw [bs i no] at h
  have : d=0 := by simpa [da,a,hi] using h
  omega

/-- The full-use triangulation, when the circuit points are present,
has precisely the empty independent simplices as faces. -/
theorem face_iff_empty_independent {labels : List E} {C : E → Nat → Int}
    (nd : labels.Nodup) (radon : RadonClosed labels C)
    (T : SectionTriangulation labels C) (all : UsesAll T) (s : List E) :
    T.face s ↔ s.Nodup ∧ (∀ i ∈ s, i ∈ labels) ∧
      Independent labels C s ∧ EmptySimplex labels C s := by
  constructor
  · intro h
    exact ⟨T.distinct s h,T.inside s h,T.independent s h,fan_faces_empty nd T all s h⟩
  · rintro ⟨sn,sub,ind,empty⟩
    exact empty_simplex_is_face nd radon T all s sn sub ind empty

theorem full_use_triangulation_unique {labels : List E} {C : E → Nat → Int}
    (nd : labels.Nodup) (radon : RadonClosed labels C)
    (T U : SectionTriangulation labels C) (t : UsesAll T) (u : UsesAll U) :
    ∀ s, T.face s ↔ U.face s :=
  fun s => (face_iff_empty_independent nd radon T t s).trans
    (face_iff_empty_independent nd radon U u s).symm

end Papers.RadonSupport
