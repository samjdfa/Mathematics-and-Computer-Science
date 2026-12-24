import OrientationPapers.OrientationSearch
import OrientationPapers.Enumerate

namespace Papers.OrientationSearch

open Circulation

def undirectedEdges (n : ℕ) : List (Arc (Fin n)) :=
  ((List.finRange n).flatMap fun u => (List.finRange n).map (fun v => (u,v))).filter
    (fun a => decide (a.1<a.2))

theorem undirectedEdges_mem (n : ℕ) (a : Arc (Fin n)) :
    a ∈ undirectedEdges n ↔ a.1<a.2 := by
  obtain ⟨u,v⟩ := a
  constructor
  · intro h
    simpa using (List.mem_filter.mp h).2
  · intro h
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨u,Graph.fin_mem _ u,List.mem_map.mpr ⟨v,Graph.fin_mem _ v,rfl⟩⟩,by simpa using h⟩

def edgeSubsets {V : Type} : List (Arc V) → List (List (Arc V))
  | [] => [[]]
  | a::as => edgeSubsets as ++ (edgeSubsets as).map (List.cons a)

theorem edgeSubsets_sound {V : Type} {universe E : List (Arc V)} (h : E∈edgeSubsets universe) :
    ∀ a∈E, a∈universe := by
  induction universe generalizing E with
  | nil =>
    have e : E=[] := by simpa [edgeSubsets] using h
    simp [e]
  | cons a as ih =>
    rw [edgeSubsets,List.mem_append] at h
    rcases h with h | h
    · exact fun b hb => List.mem_cons_of_mem _ (ih h b hb)
    · obtain ⟨T,hT,rfl⟩ := List.mem_map.mp h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hT b hb)

theorem edgeSubsets_filter {V : Type} (universe : List (Arc V)) (test : Arc V → Bool) :
    universe.filter test ∈ edgeSubsets universe := by
  induction universe with
  | nil => simp [edgeSubsets]
  | cons a as ih =>
    cases h : test a with
    | false =>
      simp only [List.filter_cons,h,if_false,edgeSubsets,List.mem_append]
      exact Or.inl ih
    | true =>
      simp only [List.filter_cons,h,if_true,edgeSubsets,List.mem_append]
      exact Or.inr (List.mem_map_of_mem ih)

def simpleGraphs (n : ℕ) : List (List (Arc (Fin n))) := edgeSubsets (undirectedEdges n)

theorem simpleGraphs_complete (n : ℕ) (adj : Fin n → Fin n → Bool)
    (sym : ∀ u v, adj u v=adj v u) (loopfree : ∀ u, adj u u=false) :
    ∃ edges ∈ simpleGraphs n, ∀ u v,
      adj u v=true ↔ (u,v)∈edges ∨ (v,u)∈edges := by
  let es := (undirectedEdges n).filter (fun a => adj a.1 a.2)
  refine ⟨es,edgeSubsets_filter _ _,?_⟩
  intro u v
  have h (a : Arc (Fin n)) : a∈es ↔ a.1<a.2 ∧ adj a.1 a.2=true := by
    rw [List.mem_filter,undirectedEdges_mem]
  constructor
  · intro ha
    rcases Nat.lt_trichotomy u.val v.val with huv | same | hvu
    · exact Or.inl ((h (u,v)).mpr ⟨huv,ha⟩)
    · have eq : u=v := Fin.ext same
      simp [eq,loopfree] at ha
    · exact Or.inr ((h (v,u)).mpr ⟨hvu,by rwa [← sym u v]⟩)
  · rintro (a|a)
    · exact ((h (u,v)).mp a).2
    · rw [sym u v]
      exact ((h (v,u)).mp a).2

inductive ArcWalk {V : Type} (arcs : List (Arc V)) : V → List V → V → Prop
  | nil (x : V) : ArcWalk arcs x [] x
  | cons {x y z : V} {tail : List V} :
      (x,y)∈arcs → ArcWalk arcs y tail z → ArcWalk arcs x (y::tail) z

def NoDirectedCycle {V : Type} (arcs : List (Arc V)) : Prop :=
  ∀ v : V, ∀ w : List V, ArcWalk arcs v w v → w=[]

theorem ArcWalk.extend {V : Type} {arcs : List (Arc V)} {x y z : V} {tail : List V}
    (walk : ArcWalk arcs x tail y) (next : (y,z)∈arcs) :
    ArcWalk arcs x (tail++[z]) z := by
  induction walk with
  | nil => exact .cons next (.nil _)
  | cons head _ ih => exact .cons head ih

theorem ArcWalk.intermediate {V : Type} {arcs : List (Arc V)} {x z v : V} {w : List V}
    (walk : ArcWalk arcs x w z) (seen : v∈w) :
    ∃ tail, tail≠[] ∧ ArcWalk arcs x tail v := by
  induction walk with
  | nil => simp at seen
  | @cons x y z tail head rest ih =>
    rcases List.mem_cons.mp seen with rfl | inTail
    · exact ⟨[y],by simp,.cons head (.nil _)⟩
    · obtain ⟨s,hs,p⟩ := ih inTail
      exact ⟨y::s,by simp,.cons head p⟩

theorem walk_no_duplicate {V : Type} {arcs : List (Arc V)} (acyclic : NoDirectedCycle arcs)
    {x z : V} {w : List V} (path : ArcWalk arcs x w z) : (x::w).Nodup := by
  induction path with
  | nil => simp
  | @cons x y z w h tail ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro back
    obtain ⟨l,nonempty,return⟩ := ArcWalk.intermediate (.cons h tail) back
    exact nonempty (acyclic x l return)

/-- Strict topological ranks are equivalent to acyclicity. The
rank of a vertex is the length of a longest directed path ending
there, bounded by the number of vertices. -/
theorem acyclic_iff_rank {n : ℕ} (arcs : List (Arc (Fin n))) :
    NoDirectedCycle arcs ↔ ∃ rank : Fin n → Fin n, ∀ a ∈ arcs, rank a.1<rank a.2 := by
  classical
  constructor
  · intro acyclic
    have lengthBound {x y : Fin n} {w : List (Fin n)} (p : ArcWalk arcs x w y) : w.length<n := by
      have h := Graph.subset_len (x::w) (List.finRange n) (walk_no_duplicate acyclic p)
        (fun a _ => Graph.fin_mem n a)
      simpa using h
    let paths (v : Fin n) (i : ℕ) := ∃ a w, ArcWalk arcs a w v ∧ w.length=i
    have maxLen (v : Fin n) :
        ∃ r : ℕ, r<n ∧ paths v r ∧ ∀ i, paths v i → i≤r := by
      have aux (k : ℕ) : (∃ i<k, paths v i) →
          ∃ r<k, paths v r ∧ ∀ i<k, paths v i → i≤r := by
        induction k with
        | zero => rintro ⟨i,h,_⟩; omega
        | succ k ih =>
          intro visited
          by_cases last : paths v k
          · exact ⟨k,by omega,last,fun i h _ => by omega⟩
          · have prev : ∃ i<k, paths v i := by
              obtain ⟨i,hi,p⟩ := visited
              have ne : i≠k := fun eq => last (eq ▸ p)
              exact ⟨i,by omega,p⟩
            obtain ⟨r,rk,hr,hbest⟩ := ih prev
            refine ⟨r,by omega,hr,fun i hi p => hbest i ?_ p⟩
            have ne : i≠k := fun eq => last (eq ▸ p)
            omega
      obtain ⟨r,hr,works,best⟩ := aux n ⟨0,v.isLt, v,[],.nil v,rfl⟩
      exact ⟨r,hr,works,fun i ⟨a,w,p,eq⟩ => best i (eq ▸ lengthBound p) ⟨a,w,p,eq⟩⟩
    let rank (v : Fin n) : Fin n := ⟨(maxLen v).choose,(maxLen v).choose_spec.1⟩
    refine ⟨rank,?_⟩
    rintro ⟨u,v⟩ edge
    obtain ⟨x,w,walk,len⟩ := (maxLen u).choose_spec.2.1
    have bigger : paths v ((rank u).val+1) :=
      ⟨x,w++[v],walk.extend edge,by simp [len,rank]⟩
    exact (maxLen v).choose_spec.2.2 _ bigger
  · rintro ⟨rank,ordered⟩ v w path
    have rise {x y : Fin n} {w : List (Fin n)} (path : ArcWalk arcs x w y) :
        (rank x).val+w.length≤(rank y).val := by
      induction path with
      | nil => simp
      | @cons x z y w first tail ih =>
        have lt := ordered (x,z) first
        change (rank x).val<(rank z).val at lt
        simp only [List.length_cons]
        omega
    have h := rise path
    apply List.length_eq_zero_iff.mp
    omega

def rankFunctions (m : ℕ) : (n : ℕ) → List (Fin n → Fin m)
  | 0 => [fun x => Fin.elim0 x]
  | n+1 => (List.finRange m).flatMap
      (fun a => (rankFunctions m n).map (Papers.prepend a))

theorem rankFunctions_full (m n : ℕ) (f : Fin n → Fin m) : f∈rankFunctions m n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun x => Fin.elim0 x)
  | succ n ih =>
    refine List.mem_flatMap.mpr ⟨f 0,Graph.fin_mem m _,List.mem_map.mpr
      ⟨fun x => f x.succ,ih _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

def acyclicTest (n : ℕ) (arcs : List (Arc (Fin n))) : Bool :=
  (rankFunctions n n).any (fun rank => arcs.all (fun a => decide (rank a.1<rank a.2)))

theorem acyclicTest_correct (n : ℕ) (arcs : List (Arc (Fin n))) :
    acyclicTest n arcs=true ↔ NoDirectedCycle arcs := by
  rw [acyclic_iff_rank,acyclicTest,List.any_eq_true]
  constructor
  · rintro ⟨rank,_,h⟩
    exact ⟨rank,fun a ha => by simpa using List.all_eq_true.mp h a ha⟩
  · rintro ⟨rank,h⟩
    exact ⟨rank,rankFunctions_full _ _ _,List.all_eq_true.mpr (fun a ha => by simpa using h a ha)⟩

end Papers.OrientationSearch
