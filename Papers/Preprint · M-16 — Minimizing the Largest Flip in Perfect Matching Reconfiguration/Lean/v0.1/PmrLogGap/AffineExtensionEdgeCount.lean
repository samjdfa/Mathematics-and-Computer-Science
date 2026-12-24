import PmrLogGap.AffineConnectedCap

open scoped BigOperators

namespace PmrLogGap.BipartiteReach

variable {B W : Type*} [Fintype B] [Fintype W]

abbrev EdgeLabel (e : B → W → Prop) := {p : B × W // e p.1 p.2}

noncomputable def edgeCount (e : B → W → Prop) : ℕ := Nat.card (EdgeLabel e)

theorem edgeCount_left (e : B → W → Prop) :
    edgeCount e=∑ b : B, Nat.card {w // e b w} := by
  classical
  letI (b : B) : Fintype {w // e b w} := Fintype.ofFinite _
  let f : EdgeLabel e ≃ (Σ b : B, {w // e b w}) :=
    ⟨fun x => ⟨x.val.1,⟨x.val.2,x.property⟩⟩,fun x => ⟨(x.1,x.2.val),x.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [edgeCount,Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun b _ => Nat.card_eq_fintype_card.symm)

theorem edgeCount_right (e : B → W → Prop) :
    edgeCount e=∑ w : W, Nat.card {b // e b w} := by
  classical
  letI (w : W) : Fintype {b // e b w} := Fintype.ofFinite _
  let f : EdgeLabel e ≃ (Σ w : W, {b // e b w}) :=
    ⟨fun x => ⟨x.val.2,⟨x.val.1,x.property⟩⟩,fun x => ⟨(x.2.val,x.1),x.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [edgeCount,Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun w _ => Nat.card_eq_fintype_card.symm)

private theorem card_two_values {T : Type*} (a b : T) (hab : a≠b) :
    Nat.card {x // x=a ∨ x=b}=2 := by
  classical
  let f : Bool → {x // x=a ∨ x=b} := fun c =>
    if c then ⟨a,Or.inl rfl⟩ else ⟨b,Or.inr rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      cases c <;> cases d <;> simp_all [f]
    · rintro ⟨x,rfl|rfl⟩
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card,Fintype.card_bool]

private theorem ear_left_old_fiber (e : Option B → Option W → Prop) (r : ℕ) (hr : 0<r) (b : Option B) :
    Nat.card {w // PrivateEar.Edge e r (.inl b) w} =
      Nat.card {w // e b w} + if b=none then 1 else 0 := by
  classical
  cases b with
  | none =>
    let z : Fin r := ⟨0,hr⟩
    let f : {w // e none w} ⊕ Unit ≃ {w // PrivateEar.Edge e r (.inl none) w} :=
      ⟨fun x => match x with
        | .inl w => ⟨.inl w.val,w.property⟩
        | .inr _ => ⟨.inr z,rfl⟩,
        fun w => match w with
        | ⟨.inl w,hw⟩ => .inl ⟨w,hw⟩
        | ⟨.inr _,_⟩ => .inr (),
        by rintro (w|w) <;> rfl,
        by
          rintro ⟨w,hw⟩
          cases w with
          | inl w => rfl
          | inr w => exact Subtype.ext (congrArg Sum.inr (Fin.ext hw.symm))⟩
    rw [← Nat.card_congr f,Nat.card_sum]
    simp
  | some b =>
    let f : {w // e (some b) w} ≃ {w // PrivateEar.Edge e r (.inl (some b)) w} :=
      ⟨fun w => ⟨.inl w.val,w.property⟩,
        fun w => match w with
        | ⟨.inl w,hw⟩ => ⟨w,hw⟩
        | ⟨.inr _,hw⟩ => hw.elim,
        fun _ => rfl,
        by rintro ⟨(_|_),hw⟩; · rfl; · exact hw.elim⟩
    simp [← Nat.card_congr f]

private theorem ear_left_new_fiber (e : Option B → Option W → Prop) (r : ℕ) (i : Fin r) :
    Nat.card {w // PrivateEar.Edge e r (.inr i) w}=2 := by
  change Nat.card {w : PrivateEar.Shore W r // w=Sum.inr i ∨ w=PrivateEar.successor i}=2
  apply card_two_values
  unfold PrivateEar.successor
  split
  · intro he
    have h := congrArg Fin.val (Sum.inr.inj he)
    omega
  · intro he
    exact Sum.noConfusion he

theorem ear_edge_count (e : Option B → Option W → Prop) (r : ℕ) (hr : 0<r) :
    edgeCount (PrivateEar.Edge e r)=edgeCount e+(2*r+1) := by
  classical
  rw [edgeCount_left,edgeCount_left,Fintype.sum_sum_type]
  simp only [ear_left_old_fiber _ _ hr,ear_left_new_fiber,Finset.sum_add_distrib]
  have hSingle : (∑ b : Option B, (if b=none then 1 else 0 : ℕ))=1 := by
    rw [Finset.sum_eq_single none]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hSingle]
  simp
  omega

private theorem pendant_right_old_fiber (e : B → W → Prop) (a : B) (r : ℕ) (w : W) :
    Nat.card {b // Pendant.Adj e a r b (.inl w)}=Nat.card {b // e b w} := by
  let f : {b // e b w} ≃ {b // Pendant.Adj e a r b (.inl w)} :=
    ⟨fun b => ⟨.inl b.val,b.property⟩,fun b => match b with
      | ⟨.inl b,hb⟩ => ⟨b,hb⟩
      | ⟨.inr _,hb⟩ => hb.elim,
      fun _ => rfl,by rintro ⟨(_|_),hb⟩; · rfl; · exact hb.elim⟩
  exact (Nat.card_congr f).symm

private theorem pendant_right_new_fiber (e : B → W → Prop) (a : B) (r : ℕ) (i : Fin r) :
    Nat.card {b // Pendant.Adj e a r b (.inr i)}=2 := by
  let prev : B ⊕ Fin r :=
    if hi : i.val=0 then .inl a else .inr ⟨i.val-1,by have := i.isLt; omega⟩
  have hClass (b : B ⊕ Fin r) :
      Pendant.Adj e a r b (.inr i) ↔ b=Sum.inr i ∨ b=prev := by
    cases b with
    | inl b =>
      by_cases hi : i.val=0 <;> simp [prev,hi,Pendant.Adj]
    | inr j =>
      by_cases hi : i.val=0
      · have he : i.val≠j.val+1 := by omega
        simp [Pendant.Adj,prev,hi,he,eq_comm]
      · have he : i.val=j.val+1 ↔ j.val=i.val-1 := by omega
        simp [Pendant.Adj,prev,hi,he,Fin.ext_iff,eq_comm]
  let f : {b // Pendant.Adj e a r b (.inr i)} ≃ {b // b=Sum.inr i ∨ b=prev} :=
    ⟨fun b => ⟨b.val,(hClass b.val).mp b.property⟩,
      fun b => ⟨b.val,(hClass b.val).mpr b.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr f]
  apply card_two_values
  unfold prev
  split
  · intro he
    exact Sum.noConfusion he
  · intro he
    have h := congrArg Fin.val (Sum.inr.inj he)
    omega

theorem pendant_edge_count (e : B → W → Prop) (a : B) (r : ℕ) :
    edgeCount (Pendant.Adj e a r)=edgeCount e+2*r := by
  classical
  rw [edgeCount_right,edgeCount_right,Fintype.sum_sum_type]
  simp [pendant_right_old_fiber,pendant_right_new_fiber]
  omega

end PmrLogGap.BipartiteReach

namespace PmrLogGap.Affine.Core

open BipartiteReach

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

theorem affine_extension_edge_count (F : Incidence occ lit) (h : 0<v+q)
    (ear pad : ℕ) (hr : 0<ear) (a : C (g := g)) :
    edgeCount (affineOutputAdj F h ear pad a)=edgeCount (Edge F)+2*ear+1+2*pad := by
  let e := terminalLabels (occ := occ) (lit := lit) (g := g) h
  let f : EdgeLabel (boundaryAdj F h) ≃ EdgeLabel (Edge F) :=
    ⟨fun x => ⟨(e x.val.2,e x.val.1),x.property⟩,
      fun x => ⟨(e.symm x.val.2,e.symm x.val.1),by simpa [boundaryAdj,e] using x.property⟩,
      by intro x; apply Subtype.ext; simp,
      by intro x; apply Subtype.ext; simp⟩
  have he : edgeCount (boundaryAdj F h)=edgeCount (Edge F) := Nat.card_congr f
  unfold affineOutputAdj
  rw [pendant_edge_count,ear_edge_count _ _ hr,he]
  omega

end PmrLogGap.Affine.Core
