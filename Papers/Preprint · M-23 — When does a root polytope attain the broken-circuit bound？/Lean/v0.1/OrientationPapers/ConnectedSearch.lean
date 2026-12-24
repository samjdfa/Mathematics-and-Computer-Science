import OrientationPapers.GraphSearch

namespace Papers.OrientationSearch

open Circulation EhrhartCoefficients

def vertexSubsets {V : Type} : List V → List (List V)
  | [] => [[]]
  | v::vs => vertexSubsets vs ++ (vertexSubsets vs).map (List.cons v)

theorem vertexSubsets_filter {V : Type} (vs : List V) (p : V → Bool) :
    vs.filter p∈vertexSubsets vs := by
  induction vs with
  | nil => simp [vertexSubsets]
  | cons a as ih =>
    cases h : p a with
    | false =>
      simp only [List.filter_cons,h,if_false,vertexSubsets,List.mem_append]
      exact Or.inl ih
    | true =>
      simp only [List.filter_cons,h,if_true,vertexSubsets,List.mem_append]
      exact Or.inr (List.mem_map_of_mem ih)

def allowedCuts (n : ℕ) : List (List (Fin n)) := (vertexSubsets (List.finRange n)).filter
  (fun S => !S.isEmpty && (List.finRange n).any (fun z => !S.contains z))

def edgesWithReverse {V : Type} (es : List (Arc V)) : List (Arc V) :=
  es++es.map reverseArc

def Connected {V : Type} (es : List (Arc V)) : Prop :=
  ∀ x y : V, ∃ tail, ArcWalk (edgesWithReverse es) x tail y

def crosses {V : Type} [DecidableEq V] (S : List V) (a : Arc V) : Bool :=
  xor (S.contains a.1) (S.contains a.2)

def connectedTest (n : ℕ) (es : List (Arc (Fin n))) : Bool :=
  (allowedCuts n).all (fun S => es.any (crosses S))

theorem connectedTest_correct (n : ℕ) (es : List (Arc (Fin n))) :
    connectedTest n es=true ↔ Connected es := by
  classical
  constructor
  · intro pass x y
    change ∃ tail, ArcWalk _ x tail y
    by_contra no
    let seen (z : Fin n) : Prop := ∃ tail, ArcWalk (edgesWithReverse es) x tail z
    let S := (List.finRange n).filter (fun z => decide (seen z))
    have hx : seen x := ⟨[],.nil _⟩
    have mem (z : Fin n) : z ∈ S ↔ seen z := by
      constructor
      · intro h
        simpa using (List.mem_filter.mp h).2
      · intro h
        exact List.mem_filter.mpr ⟨Graph.fin_mem _ _, by simp [h]⟩
    have yes : x∈S := (mem _).mpr hx
    have ny : y∉S := fun h => no ((mem _).mp h)
    have check : S∈allowedCuts n := by
      apply List.mem_filter.mpr
      refine ⟨vertexSubsets_filter _ _,Bool.and_eq_true.mpr ⟨?_,?_⟩⟩
      · cases empty : S with
        | nil => simp [empty] at yes
        | cons a as => simp
      · exact List.any_eq_true.mpr ⟨y,Graph.fin_mem _ _,by simpa using ny⟩
    obtain ⟨⟨u,v⟩,huv,cross⟩ := List.any_eq_true.mp (List.all_eq_true.mp pass S check)
    have forward : (u,v)∈edgesWithReverse es := List.mem_append.mpr (.inl huv)
    have back : (v,u)∈edgesWithReverse es := List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨(u,v),huv,rfl⟩))
    have heal (a b : Fin n) (step : (a,b)∈edgesWithReverse es) (ha : a∈S) : b∈S := by
      obtain ⟨route,w⟩ := (mem a).mp ha
      exact (mem b).mpr ⟨route++[b],w.extend step⟩
    cases h₁ : S.contains u <;> cases h₂ : S.contains v <;>
      simp only [crosses,h₁,h₂,xor] at cross
    · exact (by simpa using h₁ : u∉S) (heal v u back (by simpa using h₂))
    · exact (by simpa using h₂ : v∉S) (heal u v forward (by simpa using h₁))
  · intro yes
    apply List.all_eq_true.mpr
    intro S hS
    have legal := Bool.and_eq_true.mp (List.mem_filter.mp hS).2
    obtain ⟨v,_,out⟩ := List.any_eq_true.mp legal.2
    have vout : v∉S := by simpa using out
    have non : S≠[] := by
      intro h
      simp [h] at legal
    obtain ⟨u,uin⟩ : ∃ u, u∈S := by
      cases h : S with
      | nil => exact False.elim (non h)
      | cons a as => exact ⟨a,by simp⟩
    obtain ⟨tail,walk⟩ := yes u v
    have crossing {u v : Fin n} {tail : List (Fin n)} (w : ArcWalk (edgesWithReverse es) u tail v)
        (iu : u∈S) (ov : v∉S) : ∃ a∈es, crosses S a=true := by
      induction w with
      | nil => exact False.elim (ov iu)
      | @cons u' y z rest head later ih =>
        by_cases seen : y∈S
        · exact ih seen ov
        · rcases List.mem_append.mp head with old | rev
          · exact ⟨(u',y),old,by simp [crosses,iu,seen]⟩
          · obtain ⟨f,hf,h⟩ := List.mem_map.mp rev
            obtain ⟨a,b⟩ := f
            have keys : b=u' ∧ a=y := Prod.mk.inj h
            obtain ⟨rfl,rfl⟩ := keys
            exact ⟨(y,u'),hf,by simp [crosses,iu,seen]⟩
    exact List.any_eq_true.mpr (crossing walk uin vout)

def connectedGraphs (n : ℕ) : List (List (Arc (Fin n))) :=
  (simpleGraphs n).filter (connectedTest n)

theorem connectedGraphs_mem (n : ℕ) (es : List (Arc (Fin n))) :
    es∈connectedGraphs n ↔ es∈simpleGraphs n ∧ Connected es := by
  rw [connectedGraphs,List.mem_filter,connectedTest_correct]

theorem acyclic_same_arcs {V : Type} (as bs : List (Arc V)) (same : ∀ a, a∈as ↔ a∈bs) :
    NoDirectedCycle as ↔ NoDirectedCycle bs := by
  have mapWalk {A B : List (Arc V)} (sub : ∀ a∈A, a∈B)
      {x y : V} {w : List V} (p : ArcWalk A x w y) : ArcWalk B x w y := by
    induction p with
    | nil => exact .nil _
    | cons first tail ih => exact .cons (sub _ first) ih
  exact ⟨fun h v w p => h v w (mapWalk (fun a => (same a).mpr) p),
    fun h v w p => h v w (mapWalk (fun a => (same a).mp) p)⟩

def chosenProfiles (n : ℕ) (acyclicOnly : Bool) (es : List (Arc (Fin n))) : List (ℕ → Int) :=
  ((directions es).filter (fun as => !acyclicOnly || acyclicTest n as)).map (orientationProfile n)

theorem chosenProfiles_complete (n : ℕ) (acyclicOnly : Bool) (es : List (Arc (Fin n)))
    (wellFormed : Unoriented es) (p : ℕ → Int) :
    p∈chosenProfiles n acyclicOnly es ↔
      ∃ D : GraphSupportRule.Orientation (Fin n), Represents es D.arcs ∧
        (acyclicOnly=true → NoDirectedCycle D.arcs) ∧ p=orientationProfile n D.arcs := by
  constructor
  · intro hp
    obtain ⟨as,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hm,test⟩ := List.mem_filter.mp ha
    obtain ⟨nd,dir⟩ := directions_unoriented wellFormed hm
    refine ⟨⟨as,nd,dir⟩,represents_directions hm,?_ ,rfl⟩
    intro h
    apply (acyclicTest_correct n as).mp
    simpa [h] using test
  · rintro ⟨D,reps,acyc,rfl⟩
    let as := chooseDirections D.arcs es
    have same := chooseDirections_exact ⟨D.unique,D.direction⟩ reps
    refine List.mem_map.mpr ⟨as,List.mem_filter.mpr ⟨chooseDirections_mem _ _,?_⟩,
      profile_same_arcs _ _ _ same⟩
    cases ae : acyclicOnly
    · simp
    · have ht := (acyclic_same_arcs _ _ same).mpr (acyc ae)
      simpa [ae] using (acyclicTest_correct n as).mpr ht

def greatestTest (n : ℕ) (profiles : List (ℕ → Int)) : Bool :=
  profiles.any fun p => (List.range n).map p == coordinateMax n profiles

theorem greatestTest_correct (n : ℕ) (profiles : List (ℕ → Int))
    (pos : ∀ p ∈ profiles, ∀ i<n, 0≤p i)
    (degree : ∀ p ∈ profiles, ∀ i≥n, p i=0) :
    greatestTest n profiles=true ↔ ∃ p∈profiles, ∀ q∈profiles, ∀ i, q i≤p i := by
  rw [greatestTest,List.any_eq_true]
  simpa only [beq_iff_eq] using finite_greatest_test n profiles pos degree

end Papers.OrientationSearch
