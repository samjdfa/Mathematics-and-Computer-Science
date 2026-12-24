import SmoothEntropyRelease.FiberOracleMachine
import SmoothEntropyRelease.CountingPaths

namespace SmoothEntropyRelease

open Finset
open scoped BigOperators Classical

noncomputable section

def zeroExtend (r k : ℕ) (x : BitStrings r) : BitStrings (r+k) :=
  Fin.addCases x (fun _ => 0)

def savedSubcube (r k : ℕ) : Finset (BitStrings (r+k)) :=
  univ.image (zeroExtend r k)

theorem savedSubcube_card (r k : ℕ) : (savedSubcube r k).card=2^r := by
  have hinj : Function.Injective (zeroExtend r k) := by
    intro x y h
    funext i
    simpa [zeroExtend] using congrFun h (i.castAdd k)
  simp [savedSubcube,card_image_of_injective _ hinj,BitStrings,F₂,Fintype.card_pi]

def subcubeMask (r k : ℕ) (s : BitStrings (r+k)) := zeroExtend r k (fun i => s (i.castAdd k))

def subcubeSeeds (r k pad : ℕ) :
    BitStrings (3+((r+k)+pad)) ≃ BitStrings 3 × (BitStrings (r+k) × BitStrings pad) :=
  (splitPath 3 _).trans (Equiv.prodCongr (Equiv.refl _) (splitPath _ _))

def subcubeOutput (r k pad : ℕ) (s : BitStrings (3+((r+k)+pad))) : BitStrings (r+k) :=
  let p := subcubeSeeds r k pad s
  if p.1=(fun _ => 1) then p.2.1 else subcubeMask r k p.2.1

theorem subcubeOutput_mean (r k pad : ℕ) (f : BitStrings (r+k) → ℝ) :
    (∑ y, circuitLaw (subcubeOutput r k pad) y*f y) =
      (1/8)*(∑ y, uniformLaw _ y*f y)+(7/8)*(∑ y, uniformLaw _ y*f (subcubeMask r k y)) := by
  let e := subcubeSeeds r k pad
  let one : BitStrings 3 := fun _ => 1
  let D : ℝ := 2^(r+k)
  let I : ℝ := 2^pad
  have hD : 0<D := by dsimp [D]; positivity
  have hI : 0<I := by dsimp [I]; positivity
  have hcard : (Fintype.card (BitStrings (3+((r+k)+pad))) : ℝ)=8*D*I := by
    simp [D,I,BitStrings,F₂,Fintype.card_pi,pow_add]; ring
  have hc : (Fintype.card (BitStrings (r+k)) : ℝ)=D := by simp [D,BitStrings,F₂,Fintype.card_pi]
  have hi : (Fintype.card (BitStrings pad) : ℝ)=I := by simp [I,BitStrings,F₂,Fintype.card_pi]
  have h7 : ((univ.erase one : Finset (BitStrings 3)).card:ℝ)=7 := by
    simp [card_erase_of_mem,BitStrings,F₂,Fintype.card_pi]
  rw [←circuit_observable_mean,←Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  let U (b : BitStrings 3) (y : BitStrings (r+k)) := if b=one then y else subcubeMask r k y
  have he (b : BitStrings 3) : (∑ v : BitStrings (r+k) × BitStrings pad,
      uniformLaw _ (e.symm (b,v))*f (subcubeOutput r k pad (e.symm (b,v)))) =
      (∑ y, f (U b y))/(8*D) := by
    rw [Fintype.sum_prod_type,Finset.sum_div]
    apply sum_congr rfl
    intro y _
    have hg (z : BitStrings pad) : subcubeOutput r k pad (e.symm (b,y,z))=U b y := by
      change (if (e (e.symm (b,y,z))).1=one then _ else _)=_
      rw [e.apply_symm_apply]; rfl
    simp [hg,uniformLaw,uniformHeight,hcard,hi,nsmul_eq_mul]; field_simp; ring
  simp_rw [he]
  rw [←sum_erase_add _ _ (mem_univ one)]
  have hconst : (∑ b ∈ univ.erase one, (∑ y, f (U b y))/(8*D)) =
      7*((∑ y, f (subcubeMask r k y))/(8*D)) := by
    calc
      _ = ∑ _ ∈ univ.erase one, (∑ y, f (subcubeMask r k y))/(8*D) :=
        sum_congr rfl fun b hb => by simp [U,(mem_erase.mp hb).1]
      _ = _ := by simp [h7,nsmul_eq_mul]
  rw [hconst]
  simp [U,uniformLaw,uniformHeight,hc,←mul_sum]; ring

theorem subcube_full_support_low (r k pad : ℕ) :
    let C := subcubeOutput r k pad
    let A := savedSubcube r k
    A.card=2^r ∧ (∀ y, 0<circuitLaw C y) ∧
      groupMass A (circuitLaw C)=7/8+(1/8)*((2:ℝ)^r/(2:ℝ)^(r+k)) := by
  intro C A
  refine ⟨savedSubcube_card r k,?_,?_⟩
  · intro y
    have h := subcubeOutput_mean r k pad (fun x => if x=y then 1 else 0)
    have hn : 0≤∑ x : BitStrings (r+k), uniformLaw _ x*(if subcubeMask r k x=y then 1 else 0) :=
      sum_nonneg fun x _ => mul_nonneg ((uniformLaw_probability _).1 x) (by split <;> norm_num)
    have hU : 0<uniformLaw (BitStrings (r+k)) y := by unfold uniformLaw uniformHeight; positivity
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at h
    change 0<circuitLaw (subcubeOutput r k pad) y
    simp only [mul_ite,mul_one,mul_zero] at hn
    linarith
  · have ha (x : BitStrings (r+k)) : subcubeMask r k x∈A :=
      mem_image.mpr ⟨_,mem_univ _,rfl⟩
    have h := subcubeOutput_mean r k pad (fun x => if x∈A then 1 else 0)
    simp only [ha,if_true,mul_one,(uniformLaw_probability _).2,mul_ite,mul_zero,←sum_filter] at h
    change (∑ y ∈ A, circuitLaw C y)=_
    simpa [A,C,uniformLaw,uniformHeight,savedSubcube_card,BitStrings,F₂,Fintype.card_pi,
      nsmul_eq_mul,div_eq_mul_inv,add_comm] using h

end
end SmoothEntropyRelease
