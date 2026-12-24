import PmrLogGap.AffineBoundary
import PmrLogGap.PendantPadding

namespace PmrLogGap.Affine.Core

open PmrLogGap.NicePath PmrLogGap.PrivateEar PmrLogGap.RelativeRoute

variable {v q : ℕ} {occ : Fin v → ℕ} {lit : Fin q → ℕ} {g : ℕ}

def trackAtNice {F : Incidence occ lit} {h : 0<v+q} {k : ℕ}
    (P : Path (boundaryAdj (g := g) F h) k) (j : ℕ) : Vertex (g := g) :=
  if hj : j/2<k+1 then
    if j%2=0 then .inr (terminalLabels h (P.black ⟨j/2,hj⟩))
    else .inl (terminalLabels h (P.white ⟨j/2,hj⟩))
  else .inr (coreTerminal h)

@[simp] theorem trackAtNice_black {F : Incidence occ lit} {h : 0<v+q} {k : ℕ}
    (P : Path (boundaryAdj (g := g) F h) k) (i : Fin (k+1)) :
    trackAtNice P (2*i.val)=.inr (terminalLabels h (P.black i)) := by
  have he : 2*i.val/2=i.val := by omega
  simp [trackAtNice,he,i.isLt]

@[simp] theorem trackAtNice_white {F : Incidence occ lit} {h : 0<v+q} {k : ℕ}
    (P : Path (boundaryAdj (g := g) F h) k) (i : Fin (k+1)) :
    trackAtNice P (2*i.val+1)=.inl (terminalLabels h (P.white i)) := by
  have he : (2*i.val+1)/2=i.val := by omega
  simp [trackAtNice,he,i.isLt]

def trackOfNice {F : Incidence occ lit} {h : 0<v+q} {k : ℕ}
    (P : Path (boundaryAdj (g := g) F h) k) :
    SimpleTrack (Undirected F) (2*k+1) where
  at := trackAtNice P
  injectiveOn i j hi hj he := by
    let a : Fin (k+1) := ⟨i/2,by omega⟩
    let b : Fin (k+1) := ⟨j/2,by omega⟩
    have ha : a.val=i/2 := rfl
    have hb : b.val=j/2 := rfl
    by_cases hI : i%2=0 <;> by_cases hJ : j%2=0
    · rw [show i=2*a.val by omega,show j=2*b.val by omega,trackAtNice_black,trackAtNice_black] at he
      have hEq := congrArg Fin.val (P.black_injective ((terminalLabels h).injective (Sum.inr.inj he)))
      omega
    · rw [show i=2*a.val by omega,show j=2*b.val+1 by omega,trackAtNice_black,trackAtNice_white] at he
      exact Sum.noConfusion he
    · rw [show i=2*a.val+1 by omega,show j=2*b.val by omega,trackAtNice_white,trackAtNice_black] at he
      exact Sum.noConfusion he
    · rw [show i=2*a.val+1 by omega,show j=2*b.val+1 by omega,trackAtNice_white,trackAtNice_white] at he
      have hEq := congrArg Fin.val (P.white_injective ((terminalLabels h).injective (Sum.inl.inj he)))
      omega
  step i hi := by
    by_cases ho : i%2=0
    · let a : Fin (k+1) := ⟨i/2,by omega⟩
      have he : i=2*a.val := by dsimp [a]; omega
      rw [he,trackAtNice_black,trackAtNice_white]
      have hAdj := P.completed.edge (P.black a)
      rw [P.diagonal] at hAdj
      exact hAdj
    · let a : Fin k := ⟨i/2,by omega⟩
      have he : i=2*a.castSucc.val+1 := by dsimp [a]; omega
      rw [he,trackAtNice_white,show 2*a.castSucc.val+1+1=2*a.succ.val by simp; omega,trackAtNice_black]
      exact P.between a

private theorem trackOfNice_seen {F : Incidence occ lit} {h : 0<v+q} {k : ℕ}
    (P : Path (boundaryAdj (g := g) F h) k) (left : Bool) (x : C (g := g)) :
    Seen (trackOfNice P) (onSide left x) ↔
      ∃ j, terminalLabels h (if left then P.white j else P.black j)=x := by
  constructor
  · rintro ⟨i,hi,he⟩
    let a : Fin (k+1) := ⟨i/2,by omega⟩
    have ha : a.val=i/2 := rfl
    change trackAtNice P i=onSide left x at he
    by_cases hI : i%2=0
    · rw [show i=2*a.val by omega,trackAtNice_black] at he
      cases left
      · exact ⟨a,Sum.inr.inj he⟩
      · exact Sum.noConfusion he
    · rw [show i=2*a.val+1 by omega,trackAtNice_white] at he
      cases left
      · exact Sum.noConfusion he
      · exact ⟨a,Sum.inl.inj he⟩
  · rintro ⟨j,rfl⟩
    cases left
    · exact ⟨2*j.val,by have := j.isLt; omega,trackAtNice_black P j⟩
    · exact ⟨2*j.val+1,by have := j.isLt; omega,trackAtNice_white P j⟩

/-- The completing matching of a NicePath restricts to a perfect
matching after its path vertices are deleted, in the actual core. -/
theorem trackOfNice_cover {F : Incidence occ lit} {h : 0<v+q} {k : ℕ}
    (P : Path (boundaryAdj (g := g) F h) k) :
    Nonempty (CoverMatching (Undirected F) (fun x => ¬ Seen (trackOfNice P) x)) := by
  classical
  let e := terminalLabels (occ := occ) (lit := lit) (g := g) h
  let f := e.symm.trans (P.completed.partner.trans e)
  have hf (i : Fin (k+1)) : f (e (P.black i))=e (P.white i) := by
    simp [f,P.diagonal]
  have hLive (x : C (g := g)) :
      Seen (trackOfNice P) (.inr x) ↔ Seen (trackOfNice P) (.inl (f x)) := by
    change Seen (trackOfNice P) (onSide false x) ↔ Seen (trackOfNice P) (onSide true (f x))
    rw [trackOfNice_seen P false,trackOfNice_seen P true]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,(hf i).symm⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,f.injective ((hf i).trans hi)⟩
  let R (x y : Vertex (g := g)) : Prop :=
    match x,y with
    | .inr r,.inl l => f r=l ∧ ¬ Seen (trackOfNice P) (.inr r)
    | .inl l,.inr r => f r=l ∧ ¬ Seen (trackOfNice P) (.inr r)
    | _,_ => False
  refine ⟨⟨R,?_,?_,?_,?_⟩⟩
  · intro x y he
    cases x <;> cases y <;> exact he
  · intro x y he
    cases x <;> cases y <;> try exact he.elim
    · obtain ⟨rfl,_⟩ := he
      have hAdj := P.completed.edge (e.symm _)
      simpa [boundaryAdj,f] using hAdj
    · obtain ⟨rfl,_⟩ := he
      have hAdj := P.completed.edge (e.symm _)
      simpa [boundaryAdj,f] using hAdj
  · intro x y he
    cases x <;> cases y <;> try exact he.elim
    · obtain ⟨rfl,h⟩ := he
      exact ⟨fun hf => h ((hLive _).mpr hf),h⟩
    · obtain ⟨rfl,h⟩ := he
      exact ⟨h,fun hf => h ((hLive _).mpr hf)⟩
  · intro x hx
    cases x with
    | inr x =>
      refine ⟨.inl (f x),⟨rfl,hx⟩,?_⟩
      rintro (y|y) hy
      · exact congrArg Sum.inl hy.1.symm
      · exact hy.elim
    | inl x =>
      have hr : ¬ Seen (trackOfNice P) (.inr (f.symm x)) :=
        fun he => hx (by simpa using (hLive (f.symm x)).mp he)
      refine ⟨.inr (f.symm x),⟨f.apply_symm_apply x,hr⟩,?_⟩
      rintro (y|y) hy
      · exact hy.elim
      · exact congrArg Sum.inr (f.injective (hy.1.trans (f.apply_symm_apply x).symm))

/-- The actual nice-path interface has the same exact affine
minimum, in both directions, as the labelled simple track. -/
theorem affine_nice_path_minimum (F : Incidence occ lit) (hq : 0<q) :
    let h : 0<v+q := by omega
    let d := baseline occ q
    let u := fewestUnsatisfied (incidenceFormula F)
    let k := (d+2*g*u)/2
    2*k+1=d+2*g*u ∧ Nonempty (Path (boundaryAdj (g := g) F h) k) ∧
      ∀ l, Nonempty (Path (boundaryAdj (g := g) F h) l) → k≤l := by
  let h : 0<v+q := by omega
  let d := baseline occ q
  let u := fewestUnsatisfied (incidenceFormula F)
  let k := (d+2*g*u)/2
  have hOdd : d%2=1 := by
    dsimp [d,baseline]
    omega
  have he : 2*k+1=d+2*g*u := by dsimp [k]; omega
  obtain ⟨⟨P,hS,hE,hM⟩,hLower⟩ := affine_core_exact_minimum (g := g) F hq
  refine ⟨he,?_,?_⟩
  · rcases hM with ⟨M⟩
    rw [← he] at P hS hE M
    exact nicePath_of_track F h k P hS hE M
  · rintro l ⟨Q⟩
    have hStart : (trackOfNice Q).at 0=.inr (coreTerminal h) := by
      change trackAtNice Q (2*(0:Fin (l+1)).val)=_
      rw [trackAtNice_black,Q.start]
      rfl
    have hEnd : (trackOfNice Q).at (2*l+1)=.inl (coreTerminal h) := by
      change trackAtNice Q (2*(Fin.last l).val+1)=_
      rw [trackAtNice_white,Q.finish]
      rfl
    have hr := hLower (2*l+1) (trackOfNice Q) hStart hEnd (trackOfNice_cover Q)
    omega

end PmrLogGap.Affine.Core
