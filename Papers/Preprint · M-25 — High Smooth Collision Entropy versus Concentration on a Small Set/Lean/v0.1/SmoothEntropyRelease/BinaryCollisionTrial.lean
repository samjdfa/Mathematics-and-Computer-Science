import SmoothEntropyRelease.BitArithmetic

namespace SmoothEntropyRelease.BinaryArithmetic

/-- Evaluate the midpoint test after clearing all denominators. Inputs
u and v encode the numerator and positive denominator of the radius. -/
def collisionTrial (m N t : ℕ) (u v h : Word) : Bool :=
  let D := powerOfTwo m
  let S := powerOfTwo N
  let T := powerOfTwo t
  let one := powerOfTwo 0
  let base := times S v
  let den := times D base
  let shifted := times D (minus (times h v) (times S u))
  let num := if atMost base shifted then shifted else base
  let rest := minus den num
  let other := minus D one
  atMost (times T (plus (times other (times num num)) (times rest rest)))
    (times other (times den den))

theorem collisionTrial_spec {m N t : ℕ} (hm : 0<m) (u v h : Word)
    (hv : 0<value v) (hh : value h≤2^N) :
    collisionTrial m N t u v h =
      familyTrial (2^m) (2^N) t ((value u:ℚ)/(value v:ℚ)) (value h) := by
  let D := 2^m
  let S := 2^N
  let U := value u
  let V := value v
  let H := value h
  let base := S*V
  let den := D*base
  let num := max base (D*(H*V-S*U))
  have hd : 2≤D := pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) hm
  have hs : 0<S := by dsimp [S]; positivity
  have hden : 0<den := Nat.mul_pos (by omega) (Nat.mul_pos hs hv)
  have hnum : num≤den := by
    apply max_le
    · exact Nat.le_mul_of_pos_left base (by omega)
    · exact Nat.mul_le_mul_left D ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right V hh))
  have he : ((num:ℝ)/(den:ℝ))=max (1/(D:ℝ)) ((H:ℝ)/(S:ℝ)-(U:ℝ)/V) := by
    have hd' : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
    have hs' : (0:ℝ)<S := by exact_mod_cast hs
    have hv' : (0:ℝ)<V := by exact_mod_cast hv
    have hden' : (0:ℝ)<den := by exact_mod_cast hden
    by_cases hz : S*U≤H*V
    · rw [show (num:ℝ)=max (base:ℝ) ((D:ℝ)*((H:ℝ)*V-(S:ℝ)*U)) by
        simp [num,Nat.cast_sub hz]]
      have maxdiv (x y : ℝ) : max x y/(den:ℝ)=max (x/den) (y/den) := by
        rcases le_total x y with hh | hh
        · rw [max_eq_right hh,max_eq_right (div_le_div_of_nonneg_right hh hden'.le)]
        · rw [max_eq_left hh,max_eq_left (div_le_div_of_nonneg_right hh hden'.le)]
      rw [maxdiv]
      congr 1 <;> dsimp [den,base] <;> push_cast <;>
        field_simp [hs'.ne',hv'.ne',hd'.ne'] <;> ring
    · have hz' : (H:ℝ)*V ≤ (U:ℝ)*S := by
        simpa [mul_comm] using (show (H:ℝ)*V ≤ (S:ℝ)*U by exact_mod_cast (le_of_not_ge hz))
      have hn : num=base := by simp [num,Nat.sub_eq_zero_of_le (le_of_not_ge hz)]
      have hn' : (H:ℝ)/(S:ℝ)-(U:ℝ)/V ≤ 0 :=
        sub_nonpos.mpr ((div_le_div_iff₀ hs' hv').mpr hz')
      rw [hn,max_eq_left (hn'.trans (by positivity))]
      dsimp [den,base]; push_cast; field_simp
  let lhs := 2^t*((D-1)*num^2+(den-num)^2)
  let rhs := (D-1)*den^2
  have hcalc : collisionTrial m N t u v h=true ↔ lhs≤rhs := by
    unfold collisionTrial
    by_cases hc : base≤D*(H*V-S*U)
    · have hcmp : atMost (times (powerOfTwo N) v)
          (times (powerOfTwo m) (minus (times h v) (times (powerOfTwo N) u)))=true := by
        simpa [atMost_spec,base,D,S,H,V,U] using hc
      simp [hcmp,lhs,rhs,num,max_eq_right hc,base,den,D,S,H,V,U,pow_two]
    · have hcmp : atMost (times (powerOfTwo N) v)
          (times (powerOfTwo m) (minus (times h v) (times (powerOfTwo N) u)))=false := by
        apply Bool.eq_false_iff.mpr
        simpa [atMost_spec,base,D,S,H,V,U] using hc
      simp [hcmp,lhs,rhs,num,max_eq_left (le_of_not_ge hc),base,den,D,S,H,V,U,pow_two]
  apply Bool.eq_iff_iff.mpr
  rw [hcalc,familyTrial_spec]
  push_cast
  change lhs≤rhs ↔
    (max (1/(D:ℝ)) ((H:ℝ)/S-(U:ℝ)/V))^2+
    (1-max (1/(D:ℝ)) ((H:ℝ)/S-(U:ℝ)/V))^2/((D:ℝ)-1)≤1/(2:ℝ)^t
  rw [←he]
  have hD : 0<(D:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<D by omega))
  have hdn : 0<(den:ℝ) := by exact_mod_cast hden
  have hc : lhs≤rhs ↔ (2:ℝ)^t*(((D:ℝ)-1)*(num:ℝ)^2+((den:ℝ)-num)^2)
      ≤ ((D:ℝ)-1)*(den:ℝ)^2 := by
    dsimp [lhs,rhs]
    have hd1 : 1≤D := by omega
    constructor <;> intro h₀
    · have hh' : (2:ℝ)^t*(((D-1:ℕ):ℝ)*(num:ℝ)^2+((den-num:ℕ):ℝ)^2) ≤
          ((D-1:ℕ):ℝ)*(den:ℝ)^2 := by exact_mod_cast h₀
      simpa [Nat.cast_sub hd1,Nat.cast_sub hnum] using hh'
    · have hh' : (2:ℝ)^t*(((D-1:ℕ):ℝ)*(num:ℝ)^2+((den-num:ℕ):ℝ)^2) ≤
          ((D-1:ℕ):ℝ)*(den:ℝ)^2 := by simpa [Nat.cast_sub hd1,Nat.cast_sub hnum] using h₀
      exact_mod_cast hh'
  rw [hc]
  have hfrac : ((num:ℝ)/den)^2+(1-(num:ℝ)/den)^2/((D:ℝ)-1) =
      (((D:ℝ)-1)*(num:ℝ)^2+((den:ℝ)-num)^2)/(((D:ℝ)-1)*(den:ℝ)^2) := by
    field_simp [hD.ne',hdn.ne'] <;> ring
  rw [hfrac,div_le_div_iff₀ (mul_pos hD (sq_pos_of_pos hdn)) (by positivity),one_mul]
  constructor <;> intro h₀ <;> linarith only [h₀]

end SmoothEntropyRelease.BinaryArithmetic
