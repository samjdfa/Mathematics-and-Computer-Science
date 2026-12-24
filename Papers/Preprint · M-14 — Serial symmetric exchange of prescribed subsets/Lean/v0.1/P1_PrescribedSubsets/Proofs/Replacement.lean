import P1_PrescribedSubsets.Proofs.Matroids
import P1_PrescribedSubsets.Proofs.PartnerPartition

/-! The support-preserving replacement step in rank three. -/
namespace BasisExchange.P1.Triples
open Set Matroid
open Geometry
set_option maxHeartbeats 4000000
variable {E : Type}

private theorem diff_first {a b c : E} (hab : a ≠ b) (hac : a ≠ c) :
    ({a,b,c} : Set E) \ {a} = {b,c} := by
  ext x
  simp only [mem_diff,mem_insert_iff,mem_singleton_iff]
  constructor
  · tauto
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl),hab.symm⟩
    · exact ⟨Or.inr (Or.inr rfl),hac.symm⟩

private theorem diff_middle {a b c : E} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a,b,c} : Set E) \ {b} = {a,c} := by
  rw [Set.insert_comm a b, diff_first hab.symm hbc]

private theorem diff_last {a b c : E} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a,b,c} : Set E) \ {c} = {a,b} := by
  have h : ({a,b,c} : Set E) = {c,a,b} := by ext x; simp; tauto
  rw [h,diff_first hac.symm hbc.symm]


theorem tri_vertex_extend {M : Matroid E} {d a b u v w : E}
    (h : Tri M d a b) (k : Tri M u v w) :
    Tri M d u v ∨ Tri M d u w ∨ Tri M d v w := by
  classical
  by_cases hu : d = u
  · subst d; exact Or.inr (Or.inr k)
  by_cases hv : d = v
  · subst d; exact Or.inr (Or.inl ((tri_swap M u v w).1 k))
  by_cases hw : d = w
  · subst d; exact Or.inl ((tri_cycle M w u v).2 k)
  obtain ⟨e,he,_,hebase⟩ := symmetric_exchange h.2.2.2 k.2.2.2
    (by simp [hu,hv,hw] : d ∈ ({d,a,b} : Set E) \ {u,v,w})
  simp only [mem_diff,mem_insert_iff,mem_singleton_iff] at he
  rcases he.1 with rfl | rfl | rfl
  · exact Or.inr (Or.inr ⟨hv,hw,k.2.2.1,by rwa [diff_first k.1 k.2.1] at hebase⟩)
  · exact Or.inr (Or.inl ⟨hu,hw,k.2.1,by rwa [diff_middle k.1 k.2.2.1] at hebase⟩)
  · exact Or.inl ⟨hu,hv,k.1,by rwa [diff_last k.2.1 k.2.2.1] at hebase⟩

theorem tri_pair_extend {M : Matroid E} {d b a u v w : E}
    (h : Tri M d b a) (k : Tri M u v w) :
    Tri M d b u ∨ Tri M d b v ∨ Tri M d b w := by
  by_contra hn
  push_neg at hn
  have hh : ({u,v,w} : Set E) ⊆ M.closure {d,b} := by
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · by_contra z; exact hn.1 ((tri_iff_not_mem_closure h (tri_ground₁ k)).2 z)
    · by_contra z; exact hn.2.1 ((tri_iff_not_mem_closure h (tri_ground₂ k)).2 z)
    · by_contra z; exact hn.2.2 ((tri_iff_not_mem_closure h (tri_ground₃ k)).2 z)
  have hc := M.closure_subset_closure_of_subset_closure hh
  rw [k.2.2.2.closure_eq] at hc
  exact tri_not_mem_closure h (hc (tri_ground₃ h))

theorem closure_of_not_pair {N : Bool → Matroid E} {s : Bool} {d a b u : E}
    (h : Tri (N s) d a b) (hu : u ∈ (N s).E)
    (hn : ¬ (matroidGeometry N).PairNonloop s d u) :
    u ∈ (N s).closure {d} := by
  let M := N s
  have h' : Tri M d b a := (tri_cycle M a d b).1 ((tri_swap M d a b).1 h)
  have hda : u ∈ M.closure {d,a} := by
    by_contra hc
    exact hn ⟨a,(tri_cycle M a d u).1 ((tri_swap M d a u).1 ((tri_iff_not_mem_closure h hu).2 hc))⟩
  have hdb : u ∈ M.closure {d,b} := by
    by_contra hc
    have H := (tri_iff_not_mem_closure h' hu).2 hc
    exact hn ⟨b,((tri_cycle M b d u).1 ((tri_swap M d b u).1 H))⟩
  have eqU : ({d,a} : Set E) ∪ {d,b} = {d,a,b} := by ext x; simp; tauto
  have eqI : ({d,a} : Set E) ∩ {d,b} = {d} := by
    ext x; simp
    constructor
    · intro hx; rcases hx.1 with rfl | rfl
      · rfl
      · rcases hx.2 with he | he
        · exact he
        · exact (h.2.2.1 he).elim
    · rintro rfl; simp
  have hi : M.Indep (({d,a} : Set E) ∪ {d,b}) := by rw [eqU]; exact h.2.2.2.indep
  have he := hi.closure_inter_eq_inter_closure
  rw [eqI] at he
  exact he.symm ▸ (show u ∈ M.closure {d,a} ∩ M.closure {d,b} from ⟨hda,hdb⟩)


theorem tri_flip (M : Matroid E) (i a b : E) : Tri M i a b ↔ Tri M i b a :=
  (tri_swap M i a b).trans (tri_cycle M a i b)

theorem tri_nonloop {M : Matroid E} {d a b : E} (h : Tri M d a b) :
    d ∉ M.closure ∅ := by
  have hn := tri_not_mem_closure ((tri_cycle M d a b).1 h)
  exact fun hd => hn (M.closure_subset_closure (empty_subset _) hd)

theorem closure_single_eq {M : Matroid E} {d e a b : E}
    (h : Tri M e a b) (he : e ∈ M.closure {d}) :
    M.closure {e} = M.closure {d} := by
  have h' := M.closure_insert_congr (X := ∅) (e := e) (f := d)
    ⟨by simpa using he, tri_nonloop h⟩
  simpa using h'

theorem tri_parallel_iff {M : Matroid E} {d e a b c : E}
    (h : Tri M a b c) (hd : d ∈ M.E) (he : e ∈ M.E)
    (hcl : M.closure {d} = M.closure {e}) :
    Tri M d b c ↔ Tri M e b c := by
  have hbca := (tri_cycle M a b c).1 h
  rw [tri_cycle M d b c,tri_cycle M e b c,tri_iff_not_mem_closure hbca hd,tri_iff_not_mem_closure hbca he]
  have hde : d ∈ M.closure {e} := hcl ▸ (M.mem_closure_self d hd)
  have hed : e ∈ M.closure {d} := hcl.symm ▸ (M.mem_closure_self e he)
  constructor
  · intro hn hc
    exact hn (M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hc) hde)
  · intro hn hc
    exact hn (M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hc) hed)

/-- A single chosen label outside a two-element flat can replace some
element of a given basis that is also outside the flat. -/
theorem tri_exchange_across {M : Matroid E} {d b e a c f : E}
    (h : Tri M e d b) (k : Tri M a c f)
    (he : e ∉ ({a,c,f} : Set E)) :
    ∃ x y z, Geometry.Order ({a,c,f} : Set E) x y z ∧ Tri M x d b ∧ Tri M e y z := by
  obtain ⟨x,hx,hfirst,hlast⟩ := symmetric_exchange h.2.2.2 k.2.2.2
    (by simp [he] : e ∈ ({e,d,b} : Set E) \ {a,c,f})
  have hxD : x ≠ d := fun h' => hx.2 (by simp [h'])
  have hxB : x ≠ b := fun h' => hx.2 (by simp [h'])
  have hxd : Tri M x d b :=
    ⟨hxD,hxB,h.2.2.1,by rwa [diff_first h.1 h.2.1] at hfirst⟩
  have hea : e ≠ a := fun h => he (by simp [h])
  have hec : e ≠ c := fun h => he (by simp [h])
  have hef : e ≠ f := fun h => he (by simp [h])
  have ho : Geometry.Order ({a,c,f} : Set E) a c f := ⟨rfl,k.1,k.2.1,k.2.2.1⟩
  have hx' := hx.1
  simp only [mem_insert_iff,mem_singleton_iff] at hx'
  rcases hx' with rfl | rfl | rfl
  · exact ⟨x,c,f,ho,hxd,⟨hec,hef,k.2.2.1,by rwa [diff_first k.1 k.2.1] at hlast⟩⟩
  · exact ⟨x,a,f,ho.swap,hxd,⟨hea,hef,k.2.1,by rwa [diff_middle k.1 k.2.2.1] at hlast⟩⟩
  · exact ⟨x,a,c,ho.cycle.cycle,hxd,⟨hea,hec,k.1,by rwa [diff_last k.2.1 k.2.2.1] at hlast⟩⟩

/-- In a two-matroid system, the complement of two basis-pair flats
cannot have singleton union complement. -/
def CoverCondition (N : Bool → Matroid E) (R : Set E) : Prop :=
  ∀ s i a b j c d x, Tri (N s) i a b → Tri (N (!s)) j c d →
    x ∈ R → (N s).closure {i,a} ∪ (N (!s)).closure {j,c} ≠ R \ {x}

/-- The rank-two cover plus an endpoint produces a first-and-final
partner preserving one entire support. -/
theorem replacement_of_cover {N : Bool → Matroid E} {X B : Set E}
    (hground : ∀ s, (N s).E = X ∪ B) (cover : CoverCondition N (X ∪ B))
    (hdisj : Disjoint X B) {d b a c f u v w : E} {s : Bool}
    (ho : Geometry.Order X a c f) (hX : (matroidGeometry N).G a c f)
    (hd : (matroidGeometry N).First X B d)
    (hb : ∃ t, Tri (N (!s)) d b t)
    (hy : (matroidGeometry N).G u v w) (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B)
    (hcover : ∀ l ∈ B, ¬ (matroidGeometry N).PairNonloop s d l ∨ ¬ Tri (N (!s)) d b l) :
    ∃ e, (matroidGeometry N).First X B e ∧ (matroidGeometry N).Final B e ∧
      (matroidGeometry N).Support X s d = (matroidGeometry N).Support X s e := by
  classical
  let D := matroidGeometry N
  obtain ⟨hdB,a₀,c₀,f₀,ho₀,hdG⟩ := hd
  obtain ⟨t,ht⟩ := hb
  have hds := D.side hdG s
  have ex : ∃ e ∈ B, Tri (N (!s)) d b e ∧ D.Final B e ∧ ∃ q r, Tri (N s) e q r := by
    rcases tri_pair_extend ht (D.side hy (!s)) with h | h | h
    · exact ⟨u,hu,h,⟨hu,v,w,hv,hw,hy⟩,v,w,D.side hy s⟩
    · exact ⟨v,hv,h,⟨hv,u,w,hu,hw,(D.Gswap u v w).1 hy⟩,u,w,D.side ((D.Gswap u v w).1 hy) s⟩
    · exact ⟨w,hw,h,⟨hw,u,v,hu,hv,(D.Gcycle w u v).2 hy⟩,u,v,D.side ((D.Gcycle w u v).2 hy) s⟩
  obtain ⟨e,heB,hde,heF,q,r,heS⟩ := ex
  have heR : e ∈ (N s).E := by rw [hground]; exact Or.inr heB
  have hecl := closure_of_not_pair hds heR ((hcover e heB).resolve_right (by simpa using hde))
  have heq := (closure_single_eq heS hecl).symm
  have support_eq : D.Support X s d = D.Support X s e := by
    ext x; constructor
    · rintro ⟨y,z,k,h⟩
      exact ⟨y,z,k,(tri_parallel_iff (D.side (D.G_of_order ho k hX) s)
        (tri_ground₁ hds) heR heq).1 h⟩
    · rintro ⟨y,z,k,h⟩
      exact ⟨y,z,k,(tri_parallel_iff (D.side (D.G_of_order ho k hX) s)
        (tri_ground₁ hds) heR heq).2 h⟩
  have heX : e ∉ ({a,c,f} : Set E) := by
    rw [← ho.1]; exact fun h => disjoint_left.1 hdisj h heB
  obtain ⟨x,y,z,ord,hxdb,heyz⟩ := tri_exchange_across ((tri_cycle (N (!s)) e d b).2 hde) (D.side hX (!s)) heX
  rw [← ho.1] at ord
  have hx : x ∈ X ∪ B := Or.inl ord.mem₁
  have horig := D.side (D.G_of_order ho ord hX) s
  have hyzx := (tri_cycle (N s) x y z).1 horig
  have hxH₁ : x ∉ (N s).closure {y,z} := tri_not_mem_closure hyzx
  have hxH₂ : x ∉ (N (!s)).closure {d,b} := tri_not_mem_closure ((tri_cycle (N (!s)) x d b).1 hxdb)
  have hyes : Tri (N s) e y z := by
    by_contra hn
    have nd : ¬ Tri (N s) d y z := fun h => hn ((tri_parallel_iff horig (tri_ground₁ hds) heR heq).1 h)
    have hdcl : d ∈ (N s).closure {y,z} := by
      by_contra h
      exact nd ((tri_cycle (N s) d y z).2 ((tri_iff_not_mem_closure hyzx (tri_ground₁ hds)).2 h))
    apply cover s y z x d b t x hyzx ht hx
    ext l
    constructor
    · intro hl
      refine ⟨?_,?_⟩
      · rcases hl with h | h
        · rw [← hground s]; exact (N s).mem_ground_of_mem_closure h
        · rw [← hground (!s)]; exact (N (!s)).mem_ground_of_mem_closure h
      · rintro rfl; exact hl.elim hxH₁ hxH₂
    · intro hl
      rcases hl.1 with hxl | hbl
      · left
        rcases ord.mem_cases.mp hxl with rfl | rfl | rfl
        · exact (hl.2 rfl).elim
        · exact (N s).mem_closure_of_mem' (by simp) (tri_ground₁ hyzx)
        · exact (N s).mem_closure_of_mem' (by simp) (tri_ground₂ hyzx)
      · rcases hcover l hbl with h | h
        · left
          have hlR : l ∈ (N s).E := by rw [hground]; exact Or.inr hbl
          have hc := closure_of_not_pair hds hlR h
          exact (N s).closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hdcl) hc
        · right
          have hlR : l ∈ (N (!s)).E := by rw [hground]; exact Or.inr hbl
          by_contra h'
          exact h ((tri_iff_not_mem_closure ht hlR).2 h')
  have hg : D.G e y z := by
    cases s
    · exact ⟨hyes,heyz⟩
    · exact ⟨heyz,hyes⟩
  exact ⟨e,⟨heB,x,y,z,ord,hg⟩,heF,support_eq⟩


/-- The support-preserving replacement lemma in rank three, with a known
common endpoint and the circuit-cocircuit cover condition. -/
theorem replacement_of_endpoint {N : Bool → Matroid E} {X B : Set E}
    (hground : ∀ s, (N s).E = X ∪ B) (cover : CoverCondition N (X ∪ B))
    (hdisj : Disjoint X B) {a c f u v w : E}
    (ho : Geometry.Order X a c f) (hX : (matroidGeometry N).G a c f)
    (hy : (matroidGeometry N).G u v w) (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B) :
    (matroidGeometry N).Replacement X B := by
  classical
  let D := matroidGeometry N
  intro d hd
  by_cases hf : D.Final B d
  · exact ⟨d,hd,hf,false,rfl⟩
  obtain ⟨hdB,a₀,c₀,f₀,ho₀,hdG⟩ := hd
  have hd' : D.First X B d := ⟨hdB,a₀,c₀,f₀,ho₀,hdG⟩
  have hp := D.common_nonloop hu hv hw (tri_vertex_extend hdG.1 hy.1) (tri_vertex_extend hdG.2 hy.2)
  obtain ⟨b,hb,hb₁,hb₂⟩ := hp
  rcases D.excluded_pair_cover hb hf hdB hb₁ hb₂ with h | h
  · obtain ⟨e,he,hf,hs⟩ := replacement_of_cover hground cover hdisj ho hX hd'
      (s := false) hb₂ hy hu hv hw h
    exact ⟨e,he,hf,false,hs⟩
  · obtain ⟨e,he,hf,hs⟩ := replacement_of_cover hground cover hdisj ho hX hd'
      (s := true) hb₁ hy hu hv hw h
    exact ⟨e,he,hf,true,hs⟩

theorem reduced_cover {M : Matroid E} {C R : Set E}
    (hR : R ⊆ M.E) (hground : M.E \ C = R) :
    CoverCondition (reduced M C R) R := by
  intro s i a b j c d x h k hx
  cases s
  · exact no_singleton_cover hR hground h k hx
  · intro hn
    exact no_singleton_cover hR hground k h hx (by rwa [union_comm])

/-- Prescribed triple theorem on the two reduced matroids, provided an
endpoint exists. No replacement or intersection principle is assumed. -/
theorem reduced_serial_of_endpoint {M : Matroid E} {C X B : Set E}
    (hC : M.Indep C) (hR : X ∪ B ⊆ M.E) (hcR : Disjoint C (X ∪ B))
    (hground : M.E \ C = X ∪ B)
    (hspan : M.Spanning (X ∪ B)) (hA : M.IsBase (C ∪ X)) (hB : M.IsBase B)
    (hXB : Disjoint X B) {a b c u v w : E}
    (ho : Geometry.Order X a b c)
    (hy : (matroidGeometry (reduced M C (X ∪ B))).G u v w)
    (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B) :
    (matroidGeometry (reduced M C (X ∪ B))).Serial X B := by
  let N := reduced M C (X ∪ B)
  let D := matroidGeometry N
  have hg : ∀ s, (N s).E = X ∪ B := by
    intro s; cases s
    · exact hground
    · rfl
  have hT : ({a,b,c} : Set E) ⊆ X ∪ B := by rw [← ho.1]; exact subset_union_left
  have hX : D.G a b c := by
    apply (reduced_common_iff hC hR hcR hspan hT ho.2).2
    rw [← ho.1]
    refine ⟨hA,?_⟩
    have eq : (X ∪ B) \ X = B := by
      ext x; constructor
      · exact fun h => h.1.resolve_left h.2
      · exact fun h => ⟨Or.inr h,fun hh => disjoint_left.1 hXB hh h⟩
    rwa [eq]
  exact D.serial_of_replacement (reduced_exchange hC hR hcR hspan)
    (replacement_of_endpoint hg (reduced_cover hR hground) hXB ho hX hy hu hv hw) ho hX


/-- The actual two held bases at every one of three fresh trades.
Only the standard existence of an endpoint is supplied as a hypothesis.
This version uses no auxiliary geometry in its conclusion. -/
theorem prescribed_triple_of_endpoint {M : Matroid E} {C X B : Set E}
    (hC : M.Indep C) (hR : X ∪ B ⊆ M.E) (hcR : Disjoint C (X ∪ B))
    (hground : M.E \ C = X ∪ B)
    (hspan : M.Spanning (X ∪ B)) (hA : M.IsBase (C ∪ X)) (hB : M.IsBase B)
    (hXB : Disjoint X B) {a b c u v w : E} (ho : Geometry.Order X a b c)
    (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B)
    (hne : u ≠ v ∧ u ≠ w ∧ v ≠ w)
    (hY₁ : M.IsBase (C ∪ {u,v,w})) (hY₂ : M.IsBase ((X ∪ B) \ {u,v,w})) :
    ∃ x y z i d e, Geometry.Order X x y z ∧ i ∈ B ∧ d ∈ B ∧ e ∈ B ∧
      i ≠ d ∧ i ≠ e ∧ d ≠ e ∧
      M.IsBase (C ∪ {i,y,z}) ∧ M.IsBase ((X ∪ B) \ {i,y,z}) ∧
      M.IsBase (C ∪ {i,d,z}) ∧ M.IsBase ((X ∪ B) \ {i,d,z}) ∧
      M.IsBase (C ∪ {i,d,e}) ∧ M.IsBase ((X ∪ B) \ {i,d,e}) := by
  let D := matroidGeometry (reduced M C (X ∪ B))
  have sub : ∀ p q r : E, p ∈ X ∪ B → q ∈ X ∪ B → r ∈ X ∪ B →
      ({p,q,r} : Set E) ⊆ X ∪ B := by
    intro p q r hp hq hr l hl
    simp only [mem_insert_iff,mem_singleton_iff] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  have he := (reduced_common_iff hC hR hcR hspan (sub u v w (Or.inr hu) (Or.inr hv) (Or.inr hw)) hne).2 ⟨hY₁,hY₂⟩
  obtain ⟨x,y,z,i,d,e,ho',hi,hd,he',h₁,h₂,h₃⟩ :=
    reduced_serial_of_endpoint hC hR hcR hground hspan hA hB hXB ho he hu hv hw
  have n₁ := D.distinct false i y z h₁.1
  have n₂ := D.distinct false i d z h₂.1
  have n₃ := D.distinct false i d e h₃.1
  obtain ⟨h₁a,h₁b⟩ := (reduced_common_iff hC hR hcR hspan (sub i y z (Or.inr hi) (Or.inl ho'.mem₂) (Or.inl ho'.mem₃)) n₁).1 h₁
  obtain ⟨h₂a,h₂b⟩ := (reduced_common_iff hC hR hcR hspan (sub i d z (Or.inr hi) (Or.inr hd) (Or.inl ho'.mem₃)) n₂).1 h₂
  obtain ⟨h₃a,h₃b⟩ := (reduced_common_iff hC hR hcR hspan (sub i d e (Or.inr hi) (Or.inr hd) (Or.inr he')) n₃).1 h₃
  exact ⟨x,y,z,i,d,e,ho',hi,hd,he',n₃.1,n₃.2.1,n₃.2.2,h₁a,h₁b,h₂a,h₂b,h₃a,h₃b⟩

end BasisExchange.P1.Triples
