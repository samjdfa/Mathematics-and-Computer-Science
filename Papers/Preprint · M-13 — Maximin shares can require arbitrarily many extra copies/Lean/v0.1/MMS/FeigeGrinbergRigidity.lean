import MMS.FeigeGrinbergFillers

namespace MMS.FG

structure FillerTriple where
  head : Kind
  first : Kind
  second : Kind
  third : Kind

namespace FillerTriple

def items (a : FillerTriple) : List Kind := [a.head,a.first,a.second,a.third]

def squareMoment (a : FillerTriple) : ℤ :=
  (levelOf a.first : ℤ)^2+(levelOf a.second : ℤ)^2+(levelOf a.third : ℤ)^2

def minimumMoment : Kind → ℤ
  | .bottom k => 3*(k:ℤ)^2
  | .inter k => (k:ℤ)^2+2*((k:ℤ)+1)^2
  | _ => 0

def ExactLevels (a : FillerTriple) : Prop :=
  let x := (levelOf a.first : ℤ)
  let y := (levelOf a.second : ℤ)
  let z := (levelOf a.third : ℤ)
  match a.head with
  | .top => x=0 ∧ y=0 ∧ z=0
  | .inter k => [x,y,z].Perm [(k:ℤ),(k:ℤ)+1,(k:ℤ)+1]
  | .bottom k => x=k ∧ y=k ∧ z=k
  | _ => False

theorem local_moment_bound (ell : ℕ) (a : FillerTriple)
    (hF : filler a.head = true)
    (h₁ : mainResidue a.first ≠ 0) (h₂ : mainResidue a.second ≠ 0)
    (h₃ : mainResidue a.third ≠ 0) (hw : bundleWeight ell a.items = W ell) :
    minimumMoment a.head ≤ a.squareMoment ∧
      (a.squareMoment = minimumMoment a.head → a.ExactLevels) := by
  have hLevels := (filler_triple_levels ell a.head a.first a.second a.third hF h₁ h₂ h₃ hw).2
  let x := (levelOf a.first : ℤ)
  let y := (levelOf a.second : ℤ)
  let z := (levelOf a.third : ℤ)
  have hDef : a.squareMoment = x^2+y^2+z^2 := rfl
  rw [hDef]
  change x+y+z = _ at hLevels
  cases hKind : a.head with
  | top =>
    simp only [minimumMoment,hKind] at *
    refine ⟨by positivity,?_⟩
    intro he
    have hX : 0 ≤ x := by dsimp [x]; positivity
    have hY : 0 ≤ y := by dsimp [y]; positivity
    have hZ : 0 ≤ z := by dsimp [z]; positivity
    have h : x=0 ∧ y=0 ∧ z=0 := by omega
    simpa [ExactLevels,hKind,x,y,z] using h
  | inter k =>
    simp only [minimumMoment,hKind] at *
    have hh := (level_square_certificate (k:ℤ) x y z).1
    rw [hLevels] at hh
    refine ⟨by nlinarith,fun he => ?_⟩
    simpa [ExactLevels,hKind,x,y,z] using intermediate_square_equality (k:ℤ) x y z hLevels he
  | bottom k =>
    simp only [minimumMoment,hKind] at *
    have hh := (level_square_certificate (k:ℤ) x y z).1
    rw [hLevels] at hh
    refine ⟨by nlinarith,fun he => ?_⟩
    simpa [ExactLevels,hKind,x,y,z] using bottom_square_equality (k:ℤ) x y z hLevels he
  | _ => simp_all [filler]

private theorem moment_inventory (P : List FillerTriple)
    (h : ∀ a ∈ P, filler a.head=true) :
    (P.map squareMoment).sum =
      ((P.flatMap items).map (fun g => (levelOf g:ℤ)^2 * if filler g then 0 else 1)).sum
      + (P.map (fun a => (levelOf a.first:ℤ)^2*(filler a.first).toNat+
        (levelOf a.second:ℤ)^2*(filler a.second).toNat+
        (levelOf a.third:ℤ)^2*(filler a.third).toNat)).sum := by
  induction P with
  | nil => simp
  | cons a P ih =>
    have hf := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append] at *
    rw [ht]
    unfold squareMoment items
    cases h₁ : filler a.first <;> cases h₂ : filler a.second <;> cases h₃ : filler a.third <;>
      simp [hf,h₁,h₂,h₃] <;> ring

private theorem filler_inventory (P : List FillerTriple)
    (h : ∀ a ∈ P, filler a.head=true ∧ filler a.first=false ∧ filler a.second=false ∧ filler a.third=false) :
    (P.flatMap items).filter filler = P.map FillerTriple.head := by
  induction P with
  | nil => simp
  | cons a P ih =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h a (by simp)
    simp [items,h₀,h₁,h₂,h₃,List.flatMap_cons,List.filter_append,ih (fun x hx => h x (by simp [hx]))]

private theorem exact_each_of_equal_sum {T : Type*} (L : List T) (f g : T → ℤ)
    (h : ∀ a ∈ L, f a ≤ g a) (hSum : (L.map f).sum = (L.map g).sum) :
    ∀ a ∈ L, f a = g a := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have hs : (L.map f).sum ≤ (L.map g).sum := by
      clear hSum
      induction L with
      | nil => simp
      | cons b L ih =>
        have hb := h b (by simp)
        have ht := ih (fun b hb => h b (by simp [hb]))
        simp only [List.map_cons,List.sum_cons]
        omega
    simp only [List.map_cons,List.sum_cons] at hSum
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih (fun x hx => h x (by simp [hx])) (by omega) x hx

/-- Every filler bundle attains the integral convexity bound
when the common inventory has a reference division attaining it.
The proof compares the actual global inventories of main goods
and fillers, including multiplicities. -/
theorem forced_levels_from_inventory (ell : ℕ) (P Q : List FillerTriple)
    (hP : ∀ a ∈ P, filler a.head=true ∧ mainResidue a.first ≠ 0 ∧
      mainResidue a.second ≠ 0 ∧ mainResidue a.third ≠ 0 ∧ bundleWeight ell a.items=W ell)
    (hQ : ∀ a ∈ Q, filler a.head=true ∧ filler a.first=false ∧
      filler a.second=false ∧ filler a.third=false ∧ a.squareMoment=minimumMoment a.head)
    (hInv : (P.flatMap items).Perm (Q.flatMap items)) :
    ∀ a ∈ P, a.ExactLevels := by
  have hC : ∀ a ∈ P, filler a.head=true ∧ filler a.first=false ∧ filler a.second=false ∧ filler a.third=false := by
    intro a ha
    obtain ⟨h₀,h₁,h₂,h₃,_⟩ := hP a ha
    have H (g : Kind) (hg : mainResidue g ≠ 0) : filler g=false := by
      cases g <;> simp_all [mainResidue,filler]
    exact ⟨h₀,H _ h₁,H _ h₂,H _ h₃⟩
  have hPsum := moment_inventory P (fun a ha => (hC a ha).1)
  have hQsum := moment_inventory Q (fun a ha => (hQ a ha).1)
  have hZero (B : List FillerTriple)
      (hF : ∀ a ∈ B, filler a.head=true ∧ filler a.first=false ∧ filler a.second=false ∧ filler a.third=false) :
      (B.map (fun a => (levelOf a.first:ℤ)^2*(filler a.first).toNat+
        (levelOf a.second:ℤ)^2*(filler a.second).toNat+
        (levelOf a.third:ℤ)^2*(filler a.third).toNat)).sum=0 := by
    induction B with
    | nil => rfl
    | cons a B ih =>
      obtain ⟨_,h₁,h₂,h₃⟩ := hF a (by simp)
      simp [h₁,h₂,h₃,ih (fun x hx => hF x (by simp [hx]))]
  rw [hZero P hC,add_zero] at hPsum
  rw [hZero Q (fun a ha => ⟨(hQ a ha).1,(hQ a ha).2.1,(hQ a ha).2.2.1,(hQ a ha).2.2.2.1⟩),add_zero] at hQsum
  have hF := hInv.filter filler
  rw [filler_inventory P hC,filler_inventory Q
    (fun a ha => ⟨(hQ a ha).1,(hQ a ha).2.1,(hQ a ha).2.2.1,(hQ a ha).2.2.2.1⟩)] at hF
  have hLow : (P.map (minimumMoment ∘ FillerTriple.head)).sum =
      (Q.map (minimumMoment ∘ FillerTriple.head)).sum := by
    simpa only [List.map_map] using (hF.map minimumMoment).sum_eq
  have hHigh : (P.map squareMoment).sum = (Q.map squareMoment).sum := by
    rw [hPsum,hQsum]
    exact (hInv.map _).sum_eq
  have hRef : (Q.map squareMoment).sum = (Q.map (minimumMoment ∘ FillerTriple.head)).sum := by
    congr 1
    exact List.map_congr_left fun a ha => (hQ a ha).2.2.2.2
  have hLocal (a : FillerTriple) (ha : a ∈ P) :=
    local_moment_bound ell a (hP a ha).1 (hP a ha).2.1 (hP a ha).2.2.1
      (hP a ha).2.2.2.1 (hP a ha).2.2.2.2
  have hEq := exact_each_of_equal_sum P (minimumMoment ∘ FillerTriple.head) squareMoment
    (fun a ha => (hLocal a ha).1) ((hLow.trans hRef.symm).trans hHigh.symm)
  exact fun a ha => (hLocal a ha).2 (hEq a ha).symm

end FillerTriple
end MMS.FG
