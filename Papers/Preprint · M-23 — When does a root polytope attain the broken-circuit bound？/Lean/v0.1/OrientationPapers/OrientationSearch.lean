import OrientationPapers.ThresholdRecurrence

namespace Papers.OrientationSearch

open GraphSupportRule Circulation EhrhartCoefficients

/-- In each undirected edge position choose one directed representative. -/
def directions {V : Type} : List (Arc V) → List (List (Arc V))
  | [] => [[]]
  | a :: rest =>
    (directions rest).map (List.cons a) ++
      (directions rest).map (List.cons (reverseArc a))

def Represents {V : Type} (edges directed : List (Arc V)) : Prop :=
  (∀ a ∈ edges, a ∈ directed ∨ reverseArc a ∈ directed) ∧
  (∀ a ∈ directed, a ∈ edges ∨ reverseArc a ∈ edges)

theorem represents_directions {V : Type} {edges directed : List (Arc V)}
    (h : directed ∈ directions edges) : Represents edges directed := by
  induction edges generalizing directed with
  | nil =>
    have eq : directed = [] := by simpa [directions] using h
    subst directed
    simp [Represents]
  | cons a rest ih =>
    rw [directions, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp h
      have tail := ih hxs
      constructor
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inl List.mem_cons_self
        · exact (tail.1 b hb).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inl List.mem_cons_self
        · exact (tail.2 b hb).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp h
      have tail := ih hxs
      constructor
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inr List.mem_cons_self
        · exact (tail.1 b hb).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inr (by rw [reverseArc_twice]; exact List.mem_cons_self)
        · exact (tail.2 b hb).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

def Unoriented {V : Type} (edges : List (Arc V)) : Prop :=
  edges.Nodup ∧ ∀ a ∈ edges, reverseArc a ∉ edges

theorem directions_unoriented {V : Type} {edges directed : List (Arc V)}
    (valid : Unoriented edges) (h : directed ∈ directions edges) :
    Unoriented directed := by
  induction edges generalizing directed with
  | nil =>
    have eq : directed = [] := by simpa [directions] using h
    subst directed
    simp [Unoriented]
  | cons a rest ih =>
    obtain ⟨outside, nd⟩ := List.nodup_cons.mp valid.1
    have revOutside : reverseArc a ∉ rest :=
      fun h => valid.2 a List.mem_cons_self (List.mem_cons_of_mem _ h)
    have neq : reverseArc a ≠ a :=
      fun eq => valid.2 a List.mem_cons_self (List.mem_cons.mpr (Or.inl eq))
    have validTail : Unoriented rest :=
      ⟨nd, fun b hb hrev => valid.2 b (List.mem_cons_of_mem _ hb)
        (List.mem_cons_of_mem _ hrev)⟩
    have prepend {x : Arc V} {xs : List (Arc V)} (tail : Unoriented xs)
        (hx : x ∉ xs) (hr : reverseArc x ∉ xs) (ne : reverseArc x ≠ x) :
        Unoriented (x :: xs) := by
      refine ⟨List.nodup_cons.mpr ⟨hx,tail.1⟩, ?_⟩
      intro b hb hrev
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (List.mem_cons.mp hrev).elim ne hr
      · rcases List.mem_cons.mp hrev with eq | hrb
        · have eq' : b = reverseArc x := by rw [← eq, reverseArc_twice]
          exact hr (eq' ▸ hb)
        · exact tail.2 b hb hrb
    have noBoth (xs : List (Arc V)) (hx : xs ∈ directions rest) :
        a ∉ xs ∧ reverseArc a ∉ xs := by
      have cover := (represents_directions hx).2
      refine ⟨fun ha => (cover a ha).elim outside revOutside, ?_⟩
      intro hr
      have h := cover _ hr
      rw [reverseArc_twice] at h
      exact h.elim revOutside outside
    rw [directions, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp h
      exact prepend (ih validTail hx) (noBoth xs hx).1 (noBoth xs hx).2 neq
    · obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp h
      apply prepend (ih validTail hx) (noBoth xs hx).2
      · rwa [reverseArc_twice]
      · rw [reverseArc_twice]
        exact Ne.symm neq

def chooseDirections {V : Type} [DecidableEq V] (directed : List (Arc V))
    (edges : List (Arc V)) : List (Arc V) :=
  edges.map fun a => if a ∈ directed then a else reverseArc a

theorem chooseDirections_mem {V : Type} [DecidableEq V] (directed edges : List (Arc V)) :
    chooseDirections directed edges ∈ directions edges := by
  induction edges with
  | nil => simp [chooseDirections, directions]
  | cons a rest ih =>
    by_cases h : a ∈ directed
    · simpa [chooseDirections, directions, h] using
        (List.mem_append_left ((directions rest).map (List.cons (reverseArc a)))
          (List.mem_map_of_mem (f := List.cons a) ih))
    · simpa [chooseDirections, directions, h] using
        (List.mem_append_right ((directions rest).map (List.cons a))
          (List.mem_map_of_mem (f := List.cons (reverseArc a)) ih))

theorem chooseDirections_exact {V : Type} [DecidableEq V] {directed edges : List (Arc V)}
    (valid : Unoriented directed) (reps : Represents edges directed) (a : Arc V) :
    a ∈ chooseDirections directed edges ↔ a ∈ directed := by
  unfold chooseDirections
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    by_cases h : b ∈ directed
    · simp [h]
    · simpa [h] using (reps.1 b hb).resolve_left h
  · intro ha
    rcases reps.2 a ha with h | h
    · exact List.mem_map.mpr ⟨a,h,if_pos ha⟩
    · have no : reverseArc a ∉ directed := valid.2 _ ha
      exact List.mem_map.mpr ⟨reverseArc a,h,by rw [if_neg no, reverseArc_twice]⟩

theorem compressedBall_same_arcs (n : ℕ) (as bs : List (Arc (Fin n)))
    (same : ∀ a, a ∈ as ↔ a ∈ bs) (j : ℕ) (v : Fin n → Int) :
    v ∈ compressedBall n as j ↔ v ∈ compressedBall n bs j := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    simp only [compressedBall, nextVectors, uniqueNets_mem, List.mem_append, List.mem_flatMap,
      List.mem_map]
    constructor
    · rintro (h | ⟨z,hz,a,ha,rfl⟩)
      · exact Or.inl ((ih v).mp h)
      · exact Or.inr ⟨z,(ih z).mp hz,a,(same a).mp ha,rfl⟩
    · rintro (h | ⟨z,hz,a,ha,rfl⟩)
      · exact Or.inl ((ih v).mpr h)
      · exact Or.inr ⟨z,(ih z).mpr hz,a,(same a).mpr ha,rfl⟩

theorem profile_same_arcs (n : ℕ) (as bs : List (Arc (Fin n)))
    (same : ∀ a, a ∈ as ↔ a ∈ bs) :
    orientationProfile n as = orientationProfile n bs := by
  classical
  have counts (j : ℕ) : (compressedBall n as j).length = (compressedBall n bs j).length := by
    have h := compressedBall_same_arcs n as bs same j
    exact Nat.le_antisymm
      (Graph.subset_len _ _ (compressedBall_nodup _ _ _) (fun v => (h v).mp))
      (Graph.subset_len _ _ (compressedBall_nodup _ _ _) (fun v => (h v).mpr))
  funext i
  simp only [orientationProfile, counts]

def allProfiles (n : ℕ) (edges : List (Arc (Fin n))) : List (Nat → Int) :=
  (directions edges).map (orientationProfile n)

theorem complete_profiles (n : ℕ) (edges : List (Arc (Fin n))) (valid : Unoriented edges)
    (p : Nat → Int) :
    p ∈ allProfiles n edges ↔
      ∃ D : Orientation (Fin n), Represents edges D.arcs ∧ p = orientationProfile n D.arcs := by
  constructor
  · intro hp
    obtain ⟨ds, hd, rfl⟩ := List.mem_map.mp hp
    obtain ⟨nd, hdir⟩ := directions_unoriented valid hd
    exact ⟨⟨ds,nd,hdir⟩,represents_directions hd,rfl⟩
  · rintro ⟨D, reps, rfl⟩
    exact List.mem_map.mpr ⟨chooseDirections D.arcs edges,chooseDirections_mem _ _,
      profile_same_arcs _ _ _ (chooseDirections_exact ⟨D.unique,D.direction⟩ reps)⟩

end Papers.OrientationSearch
