import Saf.NumberedScalarDecoder

open scoped BigOperators

namespace Saf.Scalar

variable {G V E V' E' A : Type*} [Group G] [Fintype G]
  [Fintype V] [Fintype E] [Fintype V'] [Fintype E']

private theorem occurrence_count_fibre {I J : Type*} [Fintype I] [DecidableEq J]
    (f : I → J) (x : J) :
    ((Finset.univ : Finset I).toList.map f).count x=Nat.card {i : I // f i=x} := by
  classical
  letI : Fintype {i : I // f i=x} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,List.count_eq_length_filter,List.filter_map,List.length_map]
  have h :
      (Finset.univ : Finset I).toList.filter (fun a => decide (f a=x)) ~
        ((Finset.univ : Finset I).filter (fun a => f a=x)).toList := by
    apply List.perm_of_nodup_nodup
    · exact (Finset.univ : Finset I).nodup_toList.filter _
    · exact Finset.nodup_toList _
    · intro i
      simp
  simpa using h.length_eq

/-- Equal component lists yield a bijection preserving each class,
with the full multiplicity of repeated components. -/
theorem matching_fibres_of_equal_lists {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq K]
    (f : I → K) (g : J → K)
    (h : ((Finset.univ : Finset I).toList.map f).Perm ((Finset.univ : Finset J).toList.map g)) :
    ∃ e : I ≃ J, ∀ i, f i=g (e i) := by
  classical
  let IF (k : K) := {i : I // f i=k}
  let JF (k : K) := {j : J // g j=k}
  letI : ∀ k, Fintype (IF k) := fun _ => Fintype.ofFinite _
  letI : ∀ k, Fintype (JF k) := fun _ => Fintype.ofFinite _
  have hCounts (k : K) : Fintype.card (IF k)=Fintype.card (JF k) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact (occurrence_count_fibre f k).symm.trans
      ((List.perm_iff_count.mp h k).trans (occurrence_count_fibre g k))
  let e (k : K) : IF k ≃ JF k := Fintype.equivOfCardEq (hCounts k)
  let F : I ≃ Σ k, IF k :=
    ⟨fun i => ⟨f i,⟨i,rfl⟩⟩,fun d => d.2.val,fun _ => rfl,by rintro ⟨_,⟨i,rfl⟩⟩; rfl⟩
  let T : J ≃ Σ k, JF k :=
    ⟨fun j => ⟨g j,⟨j,rfl⟩⟩,fun d => d.2.val,fun _ => rfl,by rintro ⟨_,⟨j,rfl⟩⟩; rfl⟩
  exact ⟨F.trans ((Equiv.sigmaCongrRight e).trans T.symm),fun i => (e (f i) ⟨i,rfl⟩).property.symm⟩

theorem component_class_bijection (D : RankedDigraph V E G) (D' : RankedDigraph V' E' G)
    (N : ℕ) (hV : Fintype.card V≤N) (hV' : Fintype.card V'≤N)
    (hD : SimpleArcs D.digraph) (hD' : SimpleArcs D'.digraph)
    (h : (componentPresentation D N hV hD).Perm (componentPresentation D' N hV' hD')) :
    ∃ e : NontrivialComponent D.digraph ≃ NontrivialComponent D'.digraph,
      ∀ c, Nonempty (SwitchingIso (componentDigraph D.digraph c.val)
        (componentDigraph D'.digraph (e c).val)) := by
  classical
  letI : Fintype (NontrivialComponent D.digraph) := Fintype.ofFinite _
  letI : Fintype (NontrivialComponent D'.digraph) := Fintype.ofFinite _
  obtain ⟨e,he⟩ := matching_fibres_of_equal_lists
    (classOfComponent D N hV hD) (classOfComponent D' N hV' hD') h
  refine ⟨e,fun c => ?_⟩
  obtain ⟨g⟩ := component_to_representative D N hV hD c
  obtain ⟨g'⟩ := component_to_representative D' N hV' hD' (e c)
  have hClass := he c
  exact ⟨g.trans ((hClass.symm ▸ g').symm)⟩

private theorem scalar_empty_arcs [PartialOrder A] [Fintype A] [DecidableLE A]
    (D : GainDigraph V E G) [IsEmpty E] (hV : Fintype.card V=1)
    (B : RightAction G A) {v : Anchors A → ℕ} (hv : ∀ p s, v (actedAnchors B p s)=v p) :
    scalarInteger D B hv=Nat.card (Marked v) := by
  classical
  letI : Fintype (Marked v) := Fintype.ofFinite _
  simp [scalarInteger,totalLength,Fintype.card_fun,hV,Nat.card_eq_fintype_card]

theorem scalarInteger_split_isolates [PartialOrder A] [Fintype A] [DecidableLE A]
    (D : GainDigraph V E G) (B : RightAction G A)
    {v : Anchors A → ℕ} (hv : ∀ p s, v (actedAnchors B p s)=v p) :
    letI : Fintype (NontrivialComponent D) := Fintype.ofFinite _
    letI : ∀ c : Components D Set.univ, Fintype (ComponentArc D c) := fun _ => Fintype.ofFinite _
    letI : ∀ c : Components D Set.univ, Fintype (ComponentVertex D c) := fun _ => Fintype.ofFinite _
    scalarInteger D B hv =
      (∏ c : NontrivialComponent D, scalarInteger (componentDigraph D c.val) B hv)*
        (Nat.card (Marked v))^IsolateCount D := by
  classical
  letI : Fintype (NontrivialComponent D) := Fintype.ofFinite _
  letI : ∀ c : Components D Set.univ, Fintype (ComponentArc D c) := fun _ => Fintype.ofFinite _
  letI : ∀ c : Components D Set.univ, Fintype (ComponentVertex D c) := fun _ => Fintype.ofFinite _
  let P (c : Components D Set.univ) := Nonempty (ComponentArc D c)
  let f (c : Components D Set.univ) := scalarInteger (componentDigraph D c) B hv
  rw [scalarInteger_component_product D B hv,prod_over_partition f P]
  have hC (c : {c // ¬ P c}) : f c.val=Nat.card (Marked v) := by
    letI : IsEmpty (ComponentArc D c.val) := ⟨fun a => c.property ⟨a⟩⟩
    apply scalar_empty_arcs
    rw [← Nat.card_eq_fintype_card,isolated_component_vertex_card D c.val inferInstance]
  have hCount : Fintype.card {c // ¬ P c}=IsolateCount D := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun c => ⟨c.val,⟨fun a => c.property ⟨a⟩⟩⟩,
      fun c => ⟨c.val,fun ⟨a⟩ => c.property.false a⟩,fun _ => rfl,fun _ => rfl⟩
  simp [hC,hCount]

theorem isolate_count_from_component_bijection
    [PartialOrder A] [Fintype A] [DecidableLE A] [Nonempty A]
    (D : GainDigraph V E G) (D' : GainDigraph V' E' G) (B : RightAction G A)
    {v : Anchors A → ℕ} (hv : ∀ p s, v (actedAnchors B p s)=v p)
    (hX : 1<Nat.card (Marked v))
    (e : NontrivialComponent D ≃ NontrivialComponent D')
    (hComp : ∀ c, Nonempty (SwitchingIso (componentDigraph D c.val) (componentDigraph D' (e c).val)))
    (he : scalarInteger D B hv=scalarInteger D' B hv) :
    IsolateCount D=IsolateCount D' := by
  classical
  letI : Fintype (NontrivialComponent D) := Fintype.ofFinite _
  letI : Fintype (NontrivialComponent D') := Fintype.ofFinite _
  letI : ∀ c : Components D Set.univ, Fintype (ComponentArc D c) := fun _ => Fintype.ofFinite _
  letI : ∀ c : Components D Set.univ, Fintype (ComponentVertex D c) := fun _ => Fintype.ofFinite _
  letI : ∀ c : Components D' Set.univ, Fintype (ComponentArc D' c) := fun _ => Fintype.ofFinite _
  letI : ∀ c : Components D' Set.univ, Fintype (ComponentVertex D' c) := fun _ => Fintype.ofFinite _
  let F (c : NontrivialComponent D) := scalarInteger (componentDigraph D c.val) B hv
  let F' (c : NontrivialComponent D') := scalarInteger (componentDigraph D' c.val) B hv
  have hProd : (∏ c, F c)=∏ c, F' c :=
    Fintype.prod_equiv e _ _ (fun c => (Classical.choice (hComp c)).scalarInteger_eq B hv)
  have hPos : 0<∏ c : NontrivialComponent D, F c :=
    Finset.prod_pos (fun c _ => scalarInteger_positive (componentDigraph D c.val) B hv)
  rw [scalarInteger_split_isolates D B hv,scalarInteger_split_isolates D' B hv] at he
  change (∏ c, F c)*(Nat.card (Marked v))^IsolateCount D =
    (∏ c, F' c)*(Nat.card (Marked v))^IsolateCount D' at he
  rw [← hProd] at he
  exact (pow_right_strictMono₀ hX).injective (Nat.eq_of_mul_eq_mul_left hPos he)

end Saf.Scalar
