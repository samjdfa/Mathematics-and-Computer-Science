import OrientationPapers.GlobalKoszulMaps
import OrientationPapers.StressChase

namespace Papers.RealStress

open Papers.RealRadon Papers.ShellingCohomology
open Papers.StressChase

variable {n d : ℕ}
local notation "Coord" => Fin d → ℝ

variable (X Y : Finset (Fin n) → Prop) (xDown : DownClosed X) (yDown : DownClosed Y)

noncomputable def globalTermChain (r s : ℕ) : Chain where
  group := fun j => globalTerm (d := d) X Y j r s
  zero := fun _ => 0
  sub := fun _ => (·-·)
  sub_zero := fun _ => sub_zero
  sub_self := fun _ => sub_self
  eq_of_sub_zero := fun _ _ _ => sub_eq_zero.mp
  d := fun j => globalBoundary X Y j r s
  d_zero := fun _ => map_zero _
  d_sub := fun _ => map_sub _
  d_sq := fun j f => globalBoundary_squared X Y xDown yDown j r s f

noncomputable def globalVerticalChain (C : Fin n → Coord) (r s : ℕ) :
    Map (globalTermChain X Y xDown yDown (r+1) s)
      (globalTermChain X Y xDown yDown r (s+1)) where
  toFun := fun j => globalVertical X Y C j r s
  zero := fun _ => map_zero _
  sub := fun _ => map_sub _
  comm := fun j f => (global_vertical_horizontal_comm X Y C j r s f).symm

/-- The kernel of a chain map with the induced boundary. -/
def chainMapKernel {A B : Chain} (f : Map A B) : Chain where
  group := fun j => {a : A.group j // f.toFun j a=B.zero j}
  zero := fun j => ⟨A.zero j,f.zero j⟩
  sub := fun j x y => ⟨A.sub j x.val y.val,by rw [f.sub,x.property,y.property,B.sub_self]⟩
  sub_zero := fun j x => Subtype.ext (A.sub_zero j x.val)
  sub_self := fun j x => Subtype.ext (A.sub_self j x.val)
  eq_of_sub_zero := fun j x y h => Subtype.ext (A.eq_of_sub_zero j _ _ (congrArg Subtype.val h))
  d := fun j a => ⟨A.d j a.val,by rw [← f.comm,a.property,B.d_zero]⟩
  d_zero := fun j => Subtype.ext (A.d_zero j)
  d_sub := fun j a b => Subtype.ext (A.d_sub j a.val b.val)
  d_sq := fun j a => Subtype.ext (A.d_sq j a.val)

def chainKernelInclusion {A B : Chain} (f : Map A B) : Map (chainMapKernel f) A where
  toFun := fun _ a => a.val
  zero := fun _ => rfl
  sub := fun _ _ _ => rfl
  comm := fun _ _ => rfl

def chainKernelFactor {A B C : Chain} (f : Map A B) (g : Map B C)
    (zero : ∀ j a, g.toFun j (f.toFun j a)=C.zero j) : Map A (chainMapKernel g) where
  toFun := fun j a => ⟨f.toFun j a,zero j a⟩
  zero := fun j => Subtype.ext (f.zero j)
  sub := fun j a b => Subtype.ext (f.sub j a b)
  comm := fun j a => Subtype.ext (f.comm j a)

def shortExactKernel {A B : Chain} (f : Map A B)
    (onto : ∀ j, Function.Surjective (f.toFun j)) : ShortExact (chainMapKernel f) A B where
  inject := chainKernelInclusion f
  project := f
  inj := fun _ _ _ h => Subtype.ext h
  onto := onto
  kernel := fun j a => ⟨fun h => ⟨⟨a,h⟩,rfl⟩,fun ⟨b,h⟩ => h ▸ b.property⟩

def shortExactFactors {A B C : Chain} (f : Map A B) (g : Map B C)
    (zero : ∀ j a, g.toFun j (f.toFun j a)=C.zero j)
    (exact : ∀ j b, g.toFun j b=C.zero j → ∃ a, f.toFun j a=b) :
    ShortExact (chainMapKernel f) A (chainMapKernel g) where
  inject := chainKernelInclusion f
  project := chainKernelFactor f g zero
  inj := fun _ _ _ h => Subtype.ext h
  onto := by
    intro j b
    obtain ⟨a,e⟩ := exact j b.val b.property
    exact ⟨a,Subtype.ext e⟩
  kernel := by
    intro j a
    constructor
    · intro h
      exact ⟨⟨a,congrArg Subtype.val h⟩,rfl⟩
    · rintro ⟨v,rfl⟩
      exact Subtype.ext v.property

/-- The kernels in the resolved chain complexes. At exterior degree
zero there is no outgoing vertical map and the entire term is used. -/
noncomputable def resolutionKernel (C : Fin n → Coord) (r s : ℕ) : Chain :=
  match r with
  | 0 => globalTermChain X Y xDown yDown 0 s
  | i+1 => chainMapKernel (globalVerticalChain X Y xDown yDown C i s)

theorem globalTermChain_exact {rank : ℕ}
    (abs : LinksExactBelow (K := ℝ) X rank)
    (boundary : LinksExactBelow (K := ℝ) (boundaryWithin X Y) (rank-1)) (r s j : ℕ) (low : j<rank) :
    ExactAt (globalTermChain (d := d) X Y xDown yDown r s) j := by
  cases j with
  | zero =>
    intro f
    exact globalTerm_exact_below X Y xDown yDown abs boundary 0 r s low f trivial
  | succ j =>
    intro f cycle
    exact globalTerm_exact_below X Y xDown yDown abs boundary (j+1) r s low f cycle

/-- The short exact sequences in the fixed-face Koszul resolution
assemble into actual short exact sequences of global chain complexes. -/
theorem stress_resolution (C : Fin n → Coord) {rank : ℕ}
    (abs : LinksExactBelow (K := ℝ) X rank)
    (boundary : LinksExactBelow (K := ℝ) (boundaryWithin X Y) (rank-1)) (ind : ∀ F, X F → FaceIndependent C F)
    (r s : ℕ) :
    Resolution rank r (resolutionKernel X Y xDown yDown C r s) := by
  induction r generalizing s with
  | zero =>
    exact Resolution.last (fun j lt => globalTermChain_exact X Y xDown yDown abs boundary 0 s j lt)
  | succ r ih =>
    have middle := fun j lt => globalTermChain_exact X Y xDown yDown abs boundary (r+1) s j lt
    cases r with
    | zero =>
      let vertical := globalVerticalChain X Y xDown yDown C 0 s
      have onto : ∀ j, Function.Surjective (vertical.toFun j) :=
        fun j => global_vertical_terminal X Y C j s ind
      exact Resolution.more (shortExactKernel vertical onto) middle (ih (s+1))
    | succ r =>
      let f := globalVerticalChain X Y xDown yDown C (r+1) s
      let g := globalVerticalChain X Y xDown yDown C r (s+1)
      have gf : ∀ j a, g.toFun j (f.toFun j a)=
          (globalTermChain X Y xDown yDown r (s+2)).zero j :=
        fun j a => globalVertical_square X Y C j r s a
      have eq : ∀ j b, g.toFun j b=(globalTermChain X Y xDown yDown r (s+2)).zero j →
          ∃ a, f.toFun j a=b :=
        fun j b h => global_vertical_exact X Y C j r s ind b h
      exact Resolution.more (shortExactFactors f g gf eq) middle (ih (s+1))

theorem stress_chains_exact_below (C : Fin n → Coord) {rank : ℕ}
    (abs : LinksExactBelow (K := ℝ) X rank)
    (boundary : LinksExactBelow (K := ℝ) (boundaryWithin X Y) (rank-1)) (ind : ∀ F, X F → FaceIndependent C F)
    (i j : ℕ) (belowTop : j+i<rank) :
    ExactAt (resolutionKernel X Y xDown yDown C i 0) j :=
  resolution_vanishing (stress_resolution X Y xDown yDown C abs boundary ind i 0) j belowTop

end Papers.RealStress
