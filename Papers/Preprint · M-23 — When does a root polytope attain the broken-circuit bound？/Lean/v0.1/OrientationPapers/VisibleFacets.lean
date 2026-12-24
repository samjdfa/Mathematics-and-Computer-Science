import OrientationPapers.StellarSubdivision

namespace Papers.ExtremalRoot

open Papers.RadonSupport

variable {V : Type}

/-- Membership in the cone after adjoining one column, with all
rational coefficients expressed at a common positive denominator. -/
def ConeAdjoin (walls : RationalCone V) (p x : V → Int) : Prop :=
  ∃ a b d : Int, 0≤a ∧ 0≤b ∧ 0<d ∧ ∃ y, ConeInside walls y ∧
    ∀ i, d*x i=a*p i+b*y i

def VisibleFace (walls : RationalCone V) (p : V → Int) (f : IntegralFunctional V) : Prop :=
  f∈walls ∧ f.apply p<0

/-- Coning an exterior point to strictly visible facets covers
every newly added point. The first boundary point is chosen by
an extremal ratio of homogeneous integer evaluations. -/
theorem cone_adjoin_visible_in (walls : RationalCone V) (p x : V → Int)
    (D : (V → Int) → Prop) (pD : D p)
    (closed : ∀ a b : Int, ∀ u v, D u → D v → D (fun i => a*u i+b*v i))
    (adjoined : ∃ a b d : Int, 0≤a ∧ 0≤b ∧ 0<d ∧ ∃ y, D y ∧ ConeInside walls y ∧
      ∀ i, d*x i=a*p i+b*y i) :
    ConeInside walls x ∨ ∃ f, VisibleFace walls p f ∧
      ∃ a b d : Int, 0≤a ∧ 0≤b ∧ 0<d ∧ ∃ u, D u ∧ ConeInside walls u ∧
        f.apply u=0 ∧ ∀ i, d*x i=a*p i+b*u i := by
  classical
  by_cases already : ConeInside walls x
  · exact Or.inl already
  · right
    obtain ⟨a,b,d,a0,b0,dp,y,yD,hy,eq⟩ := adjoined
    have violated : ∃ f ∈ walls, f.apply x<0 := by by_contra! none; exact already none
    obtain ⟨g,hg,gn⟩ := violated
    have apply_eq (f : IntegralFunctional V) : d*f.apply x=a*f.apply p+b*f.apply y := by
      have h := congrArg f.apply (funext eq)
      simpa only [f.scale,f.add] using h
    have gp : g.apply p<0 := by
      have neg := Int.mul_neg_of_pos_of_neg dp gn
      have h := apply_eq g
      by_contra! no
      have p0 := Int.mul_nonneg a0 no
      have y0 := Int.mul_nonneg b0 (hy g hg)
      omega
    let active := walls.filter fun f => decide (f.apply p<0)
    have activeG : g∈active := List.mem_filter.mpr ⟨hg,by simp [gp]⟩
    have pos (f : IntegralFunctional V) (hf : f∈active) : 0 < -f.apply p := by
      have lt : f.apply p<0 := by simpa using (List.mem_filter.mp hf).2
      omega
    obtain ⟨f,hf,minimal⟩ := select_ratio_max active (fun f => -f.apply p)
      (fun f => -f.apply y) pos (fun eq => by simp [eq] at activeG)
    let r := -f.apply p
    let s := f.apply y
    have rp : 0<r := pos f hf
    have fw : f∈walls := (List.mem_filter.mp hf).1
    have sp : 0≤s := hy f fw
    have fg (g : IntegralFunctional V) (hg : g∈active) :
        s*(-g.apply p)≤g.apply y*r := by
      have b := minimal g hg
      simp only [Int.mul_neg] at b
      dsimp [r,s] at *
      rw [Int.mul_comm (f.apply y),Int.mul_comm (g.apply y)]
      omega
    let u (i : V) := r*y i+s*p i
    have ux (k : IntegralFunctional V) : k.apply u=r*k.apply y+s*k.apply p := by
      unfold u
      rw [k.add,k.scale,k.scale]
    have uInside : ConeInside walls u := by
      intro k hk
      rw [ux]
      by_cases kneg : k.apply p<0
      · have h := fg k (List.mem_filter.mpr ⟨hk,by simp [kneg]⟩)
        rw [Int.mul_neg,Int.mul_comm (k.apply y)] at h
        omega
      · exact Int.add_nonneg (Int.mul_nonneg rp.le (hy k hk))
          (Int.mul_nonneg sp (by omega))
    have uFace : f.apply u=0 := by rw [ux]; unfold r s; ring
    have ge : b*s≤a*r := by
      let q := -g.apply p
      have qp : 0<q := by unfold q; omega
      have bad : b*g.apply y<a*q := by
        have exact := apply_eq g
        have h := Int.mul_neg_of_pos_of_neg dp gn
        unfold q
        rw [Int.mul_neg]
        omega
      have step₁ := Int.mul_le_mul_of_nonneg_left (fg g activeG) b0
      have step₂ := Int.mul_lt_mul_of_pos_right bad rp
      change b*(s*q) ≤ b*(g.apply y*r) at step₁
      have z : (b*s)*q < (a*r)*q := by
        rw [Int.mul_assoc]
        rw [show a*r*q=a*q*r by ac_rfl]
        exact step₁.trans_lt (by simpa only [Int.mul_assoc] using step₂)
      by_contra! rev
      exact (not_lt_of_ge (Int.mul_le_mul_of_nonneg_right rev.le qp.le)) z
    refine ⟨f,⟨fw,by dsimp [r] at rp; omega⟩,a*r-b*s,b,r*d,by omega,b0,
      Int.mul_pos rp dp,u,closed r s y p yD pD,uInside,uFace,?_⟩
    intro i
    calc
      (r*d)*x i = r*(a*p i+b*y i) := by rw [Int.mul_assoc,eq]
      _ = (a*r-b*s)*p i+b*u i := by unfold u; ring

theorem cone_adjoin_visible (walls : RationalCone V) (p x : V → Int)
    (adjoined : ConeAdjoin walls p x) :
    ConeInside walls x ∨ ∃ f, VisibleFace walls p f ∧
      ∃ a b d : Int, 0≤a ∧ 0≤b ∧ 0<d ∧ ∃ u, ConeInside walls u ∧
        f.apply u=0 ∧ ∀ i, d*x i=a*p i+b*u i := by
  obtain ⟨a,b,d,a0,b0,dp,y,hy,eq⟩ := adjoined
  rcases cone_adjoin_visible_in walls p x (fun _ => True) trivial
    (fun _ _ _ _ _ _ => trivial) ⟨a,b,d,a0,b0,dp,y,trivial,hy,eq⟩ with h | h
  · exact .inl h
  · obtain ⟨f,vis,a,b,d,a0,b0,dp,u,_,hu,flat,eq⟩ := h
    exact .inr ⟨f,vis,a,b,d,a0,b0,dp,u,hu,flat,eq⟩

theorem visible_cone_subsets_adjoin (walls : RationalCone V) (p x : V → Int) :
    (ConeInside walls x ∨ ∃ f, VisibleFace walls p f ∧
      ∃ a b d : Int, 0≤a ∧ 0≤b ∧ 0<d ∧ ∃ u, ConeInside walls u ∧
        f.apply u=0 ∧ ∀ i, d*x i=a*p i+b*u i) ↔ ConeAdjoin walls p x := by
  constructor
  · rintro (ins | ⟨f,hf,a,b,d,ap,bp,dp,u,hu,zero,eq⟩)
    · exact ⟨0,1,1,by omega,by omega,by omega,x,ins,by intro i; simp⟩
    · exact ⟨a,b,d,ap,bp,dp,u,hu,eq⟩
  · exact cone_adjoin_visible walls p x

end Papers.ExtremalRoot
