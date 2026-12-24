import PmrLogGap.AffineOutputConnected

namespace PmrLogGap.BipartiteReach

variable {B W X : Type*}

def BoundedFiber (p : X → Prop) (d : ℕ) : Prop :=
  ∃ ns : List X, ns.length ≤ d ∧ ∀ x, p x → x ∈ ns

def BoundedDegree (e : B → W → Prop) (d : ℕ) : Prop :=
  (∀ b, BoundedFiber (e b) d) ∧ (∀ w, BoundedFiber (fun b => e b w) d)

theorem fiber_mono {p q : X → Prop} {d k : ℕ}
    (hpq : ∀ x, p x → q x) (h : BoundedFiber q d) (hk : d≤k) : BoundedFiber p k := by
  obtain ⟨ns,hs,hns⟩ := h
  exact ⟨ns,hs.trans hk,fun x hx => hns x (hpq x hx)⟩

theorem fiber_card [Fintype X] (p : X → Prop) [DecidablePred p] {d : ℕ}
    (h : BoundedFiber p d) : (Finset.univ.filter p).card ≤ d := by
  classical
  obtain ⟨ns,hn,hs⟩ := h
  exact ((Finset.card_le_card (show Finset.univ.filter p ⊆ ns.toFinset from
    fun x hx => List.mem_toFinset.mpr (hs x (Finset.mem_filter.mp hx).2))).trans
    List.toFinset_card_le).trans hn

private theorem successor_unique {r : ℕ} {i j : Fin r} {z : PrivateEar.Shore W r}
    (hi : PrivateEar.successor i=z) (hj : PrivateEar.successor j=z) : i=j := by
  have he := hi.trans hj.symm
  unfold PrivateEar.successor at he
  split at he <;> split at he
  · exact Fin.ext (by have h := congrArg Fin.val (Sum.inr.inj he); omega)
  · contradiction
  · contradiction
  · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)

/-- The old terminal fibers receive one neighbor each. Every internal
return-path vertex has degree at most two. -/
theorem ear_degree {e : Option B → Option W → Prop} {d : ℕ}
    (h : BoundedDegree e d) (hd : 2≤d)
    (hb : BoundedFiber (e none) (d-1)) (hw : BoundedFiber (fun b => e b none) (d-1))
    (r : ℕ) : BoundedDegree (PrivateEar.Edge e r) d := by
  classical
  constructor
  · rintro (b|i)
    · cases b with
      | some b =>
        obtain ⟨ns,hn,hs⟩ := h.1 (some b)
        refine ⟨ns.map Sum.inl,by simpa using hn,?_⟩
        rintro (w|j) he
        · exact List.mem_map.mpr ⟨w,hs w he,rfl⟩
        · exact he.elim
      | none =>
        obtain ⟨ns,hn,hs⟩ := hb
        let add := if hr : 0<r then [Sum.inr (⟨0,hr⟩ : Fin r)] else []
        refine ⟨ns.map Sum.inl ++ add,?_ ,?_⟩
        · have ha : add.length≤1 := by unfold add; split <;> simp
          simp only [List.length_append,List.length_map]
          omega
        · rintro (w|j) he
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨w,hs w he,rfl⟩)
          · have hr : 0<r := by have := j.isLt; omega
            have hj : j = ⟨0,hr⟩ := Fin.ext he
            exact List.mem_append_right _ (by simp [add,hr,hj])
    · exact ⟨[.inr i,PrivateEar.successor i],hd,fun x hx => by
        rcases hx with hx|hx <;> simp [hx]⟩
  · rintro (w|i)
    · let extra : Option (Fin r) :=
        if he : ∃ j : Fin r, PrivateEar.successor j=Sum.inl w then some (Classical.choose he) else none
      have hExtra (j : Fin r) (hj : PrivateEar.successor j=Sum.inl w) :
          extra=some j := by
        have h' : ∃ j : Fin r, PrivateEar.successor j=Sum.inl w := ⟨j,hj⟩
        unfold extra
        rw [dif_pos h']
        exact congrArg some (successor_unique (Classical.choose_spec h') hj)
      cases w with
      | some w =>
        obtain ⟨ns,hn,hs⟩ := h.2 (some w)
        refine ⟨ns.map Sum.inl,by simpa using hn,?_⟩
        rintro (b|i) he
        · exact List.mem_map.mpr ⟨b,hs b (by cases b <;> exact he),rfl⟩
        · rcases he with he|he
          · contradiction
          · unfold PrivateEar.successor at he
            split at he <;> contradiction
      | none =>
        obtain ⟨ns,hn,hs⟩ := hw
        refine ⟨ns.map Sum.inl ++ extra.toList.map Sum.inr,?_ ,?_⟩
        · have ha : extra.toList.length≤1 := by cases extra <;> simp
          simp only [List.length_append,List.length_map]
          omega
        · rintro (b|i) he
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨b,hs b (by cases b <;> exact he),rfl⟩)
          · rcases he with he|he
            · contradiction
            · exact List.mem_append_right _ (by simp [hExtra i he.symm])
    · let prev : PrivateEar.Shore B r :=
        if hi : i.val=0 then .inl none else .inr ⟨i.val-1,by have := i.isLt; omega⟩
      refine ⟨[.inr i,prev],hd,?_⟩
      rintro ((_|b)|j) he
      · simp [prev,show i.val=0 from he]
      · exact he.elim
      · rcases he with he|he
        · have hij : i=j := Sum.inr.inj he
          simp [hij]
        · unfold PrivateEar.successor at he
          split at he
          · have hij := congrArg Fin.val (Sum.inr.inj he)
            have hz : i.val≠0 := by omega
            have hp : (⟨i.val-1,by have := i.isLt; omega⟩ : Fin r)=j := Fin.ext (by omega)
            simp [prev,hz,hp]
          · contradiction

/-- The even pendant path adds only one neighbor to its black
attachment. The new vertices have degree at most two. -/
theorem pendant_degree {e : B → W → Prop} {d : ℕ} (h : BoundedDegree e d) (hd : 2≤d)
    (a : B) (ha : BoundedFiber (e a) (d-1)) (r : ℕ) :
    BoundedDegree (Pendant.Adj e a r) d := by
  classical
  constructor
  · rintro (b|i)
    · by_cases he : b=a
      · subst b
        obtain ⟨ns,hn,hs⟩ := ha
        let add : List (W ⊕ Fin r) := if hr : 0<r then [.inr ⟨0,hr⟩] else []
        refine ⟨ns.map Sum.inl ++ add,?_ ,?_⟩
        · have ha : add.length≤1 := by unfold add; split <;> simp
          simp only [List.length_append,List.length_map]
          omega
        · rintro (w|j) hj
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨w,hs w hj,rfl⟩)
          · have hr : 0<r := by have := j.isLt; omega
            have hi : j=⟨0,hr⟩ := Fin.ext hj.2
            exact List.mem_append_right _ (by simp [add,hr,hi])
      · obtain ⟨ns,hn,hs⟩ := h.1 b
        refine ⟨ns.map Sum.inl,by simpa using hn,?_⟩
        rintro (w|j) hj
        · exact List.mem_map.mpr ⟨w,hs w hj,rfl⟩
        · exact (he hj.1).elim
    · let next : Fin r := if h : i.val+1<r then ⟨i.val+1,h⟩ else i
      refine ⟨[.inr i,.inr next],hd,?_⟩
      rintro (w|j) hj
      · exact hj.elim
      · rcases hj with rfl|hj
        · simp
        · have hi : i.val+1<r := hj ▸ j.isLt
          have hEq : j=next := by unfold next; rw [dif_pos hi]; exact Fin.ext hj
          simp [hEq]
  · rintro (w|j)
    · obtain ⟨ns,hn,hs⟩ := h.2 w
      refine ⟨ns.map Sum.inl,by simpa using hn,?_⟩
      rintro (b|i) hi
      · exact List.mem_map.mpr ⟨b,hs b hi,rfl⟩
      · exact hi.elim
    · let prev : B ⊕ Fin r :=
        if hj : j.val=0 then .inl a else .inr ⟨j.val-1,by have := j.isLt; omega⟩
      refine ⟨[.inr j,prev],hd,?_⟩
      rintro (b|i) hi
      · obtain ⟨rfl,hj⟩ := hi
        simp [prev,hj]
      · rcases hi with rfl|hi
        · simp
        · have h0 : j.val≠0 := by omega
          have hEq : (⟨j.val-1,by have := j.isLt; omega⟩ : Fin r)=i := Fin.ext (by omega)
          simp [prev,h0,hEq]

end PmrLogGap.BipartiteReach

namespace PmrLogGap.Affine.Core

open BipartiteReach

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

theorem core_wire_right_degree (F : Incidence occ lit) (a : Occurrence lit)
    (t : Fin 4) (i : Fin (halfWire occ q g)) :
    BoundedFiber (fun b => Edge F b (wirePair a t i)) 2 := by
  let prev : C (g := g) := if hi : i.val=0 then wireLeft F a t else
    wirePair a t ⟨i.val-1,by have := i.isLt; omega⟩
  refine ⟨[wirePair a t i,prev],le_rfl,?_⟩
  intro b hb
  rcases (wire_right_neighbors F a t i b).mp hb with (⟨j,rfl,rfl|hj⟩|⟨rfl,hi⟩)
  · simp
  · have h0 : i.val≠0 := by omega
    have hEq : (⟨i.val-1,by have := i.isLt; omega⟩ : Fin (halfWire occ q g))=j := Fin.ext (by omega)
    simp [prev,h0,hEq]
  · simp [prev,hi]

/-- The specified wire interior remains of degree at most two
before the pendant path is attached. -/
theorem affine_wire_attachment_degree (F : Incidence occ lit) (h : 0<v+q)
    (a : Occurrence lit) (t : Fin 4) (i : Fin (halfWire occ q g)) (r : ℕ) :
    BoundedFiber (PrivateEar.Edge (boundaryAdj F h) r
      (.inl ((terminalLabels h).symm (wirePair a t i)))) 2 := by
  let e := terminalLabels (occ := occ) (lit := lit) (g := g) h
  let b := e.symm (wirePair a t i)
  have hb : b≠none := by
    intro he
    have hX := congrArg e he
    have hel : e b=wirePair a t i := e.apply_symm_apply _
    change e b=coreTerminal h at hX
    rw [hel] at hX
    simp [wirePair,coreTerminal,separator] at hX
  obtain ⟨ns,hn,hs⟩ := core_wire_right_degree F a t i
  refine ⟨ns.map (fun x => Sum.inl (e.symm x)),by simpa using hn,?_⟩
  rintro (w|j) he
  · have hw : Edge F (e w) (wirePair a t i) := by
      have he' : boundaryAdj F h b w := by cases b <;> exact he
      simpa [boundaryAdj,e,b] using he'
    exact List.mem_map.mpr ⟨e w,hs _ hw,by simp⟩
  · cases hB : b with
    | none => exact (hb hB).elim
    | some x =>
      change PrivateEar.Edge (boundaryAdj F h) r (.inl b) (.inr j) at he
      rw [hB] at he
      exact he.elim

/-- The realized output bound reduces to the core's degree and its
two terminal bounds. The pendant attachment needs no further
degree hypothesis. -/
theorem affine_output_degree_of_core (F : Incidence occ lit) (h : 0<v+q)
    (a : Occurrence lit) (t : Fin 4) (i : Fin (halfWire occ q g)) (r pad : ℕ)
    (hCore : BoundedDegree (boundaryAdj (g := g) F h) 5)
    (hb : BoundedFiber (boundaryAdj (g := g) F h none) 4)
    (hw : BoundedFiber (fun b => boundaryAdj (g := g) F h b none) 4) :
    BoundedDegree (affineOutputAdj F h r pad (wirePair a t i)) 5 := by
  exact pendant_degree (ear_degree hCore (by decide) hb hw r) (by decide) _
    (fiber_mono (fun _ he => he) (affine_wire_attachment_degree F h a t i r) (by decide)) pad

end PmrLogGap.Affine.Core
