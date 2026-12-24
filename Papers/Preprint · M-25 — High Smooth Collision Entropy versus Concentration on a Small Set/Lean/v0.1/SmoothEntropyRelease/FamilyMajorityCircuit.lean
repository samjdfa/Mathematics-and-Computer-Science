import SmoothEntropyRelease.BinaryCutoffSearch
import SmoothEntropyRelease.FiberOracleMachine

namespace SmoothEntropyRelease.BinaryArithmetic

open Finset
open scoped BigOperators Classical

theorem value_append (s t : Word) : value (s++t)=value s+2^s.length*value t := by
  induction s with
  | nil => simp [value]
  | cons a s ih => simp [value,pow_succ,ih]; ring

def seedWord {N : ℕ} (s : BitStrings N) : Word := (List.ofFn fun i => pathBit (s i)).reverse

@[simp] theorem seedWord_length {N : ℕ} (s : BitStrings N) : (seedWord s).length=N := by
  simp [seedWord]

theorem seedWord_value {N : ℕ} (s : BitStrings N) :
    value (seedWord s)=(bitPathIndex N s).val := by
  induction N with
  | zero => rfl
  | succ n ih =>
    let tail := fun i : Fin n => s i.succ
    have he : seedWord s=seedWord tail++[pathBit (s 0)] := by
      simp [seedWord,List.ofFn_succ,tail]
    have hz (a : F₂) : digit (pathBit a)=a.val := by revert a; decide
    rw [he,value_append,seedWord_length,ih]
    simp [bitPathIndex,finProdFinEquiv,tail,value,hz,Nat.mul_comm,Nat.add_comm]

def midpointWords (a b c e : Word) : Word × Word :=
  (plus (times a e) (times c b),times (powerOfTwo 1) (times b e))

theorem midpointWords_spec (a b c e : Word) (hb : 0<value b) (he : 0<value e) :
    let p := midpointWords a b c e
    0<value p.2 ∧ ((value p.1:ℚ)/(value p.2:ℚ))=
      ((value a:ℚ)/(value b:ℚ)+(value c:ℚ)/(value e:ℚ))/2 := by
  intro p
  have hb' : (value b:ℚ)≠0 := by exact_mod_cast hb.ne'
  have he' : (value e:ℚ)≠0 := by exact_mod_cast he.ne'
  simp only [p,midpointWords,plus_value,times_value,powerOfTwo_value,pow_one]
  constructor
  · positivity
  · push_cast; field_simp [hb',he']; ring

def familyGateBranch {N m : ℕ} (C : GateSampler N m) (x : BitStrings m)
    (padding : Word) (b : Bool) (seed : BitStrings N) : Bool :=
  if atMost padding (powerOfTwo N) then
    if b then !(atMost padding (seedWord seed)) else !(C.matches seed x).1
  else true

def gateMajorityCount {N m : ℕ} (C : GateSampler N m) (x : BitStrings m) (w : Word) :=
  Fintype.card {p : Bool × BitStrings N // familyGateBranch C x w p.1 p.2=true}

theorem gateMajorityCount_spec {N m : ℕ} (C : GateSampler N m) (x : BitStrings m) (w : Word) :
    gateMajorityCount C x w=(familyMajority C.result x (value w)).count := by
  have branches (test : Bool → BitStrings N → Bool) :
      Fintype.card {p : Bool × BitStrings N // test p.1 p.2=true} =
        Fintype.card {s // test false s=true}+Fintype.card {s // test true s=true} := by
    let E : {p : Bool × BitStrings N // test p.1 p.2=true} ≃
        {s // test false s=true} ⊕ {s // test true s=true} :=
      { toFun := fun p => match p with
          | ⟨(false,s),h⟩ => .inl ⟨s,h⟩
          | ⟨(true,s),h⟩ => .inr ⟨s,h⟩
        invFun := Sum.elim (fun s => ⟨(false,s.val),s.property⟩) (fun s => ⟨(true,s.val),s.property⟩)
        left_inv := by rintro ⟨⟨b,s⟩,h⟩; cases b <;> rfl
        right_inv := by rintro (s|s) <;> rfl }
    simp [Fintype.card_congr E]
  unfold gateMajorityCount
  rw [branches]
  by_cases h : value w≤2^N
  · have hb : atMost w (powerOfTwo N)=true := (atMost_spec _ _).mpr (by simpa using h)
    rw [familyMajority,if_pos h,BitCount.sharedEither_count]
    have hleft (s : BitStrings N) :
        familyGateBranch C x w false s = (seedMatchPaths C.result x).invert.test s := by
      have hm := (C.matches_spec s x).1
      cases hs : (C.matches s x).1 <;> simp_all [familyGateBranch,hb,BitCount.invert,seedMatchPaths]
    have hright (s : BitStrings N) :
        familyGateBranch C x w true s=(BitCount.const N (value w)).test s := by
      apply Bool.eq_iff_iff.mpr
      simp [familyGateBranch,hb,atMost_spec,BitCount.const,seedWord_value]
    simp only [hleft,hright]; rfl
  · have hb : atMost w (powerOfTwo N)=false := Bool.eq_false_iff.mpr (by simpa using h)
    simp [familyGateBranch,hb,familyMajority,h,BitCount.count,BitCount.accepting,BitStrings,
      Fintype.card_pi,F₂,pow_add,two_mul]

theorem binary_family_majority {N m t : ℕ} (C : GateSampler N m) (x : BitStrings m)
    (hm : 0<m) (a b c e : Word) (hb : 0<value b) (he : 0<value e)
    (horder : (value a:ℚ)/(value b:ℚ)≤(value c:ℚ)/(value e:ℚ))
    (hfamily : circuitLaw C.result=atomLaw x (circuitLaw C.result x))
    (hA : uniformHeight (BitStrings m)≤circuitLaw C.result x) :
    let mid := midpointWords a b c e
    let w := (computePadding m N t mid.1 mid.2).1
    let count := gateMajorityCount C x w
    let τ := 1/(2:ℝ)^t
    (collisionPromiseHigh (circuitLaw C.result) ((value a:ℝ)/value b) τ → 2^N<count) ∧
    (collisionPromiseLow (circuitLaw C.result) ((value c:ℝ)/value e) τ → count≤2^N) := by
  intro mid w count τ
  obtain ⟨hv,hmid⟩ := midpointWords_spec a b c e hb he
  have hpad := computePadding_spec (N := N) (t := t) hm mid.1 mid.2 hv
  rw [hmid] at hpad
  have hcount := gateMajorityCount_spec C x w
  change value w=_ at hpad
  rw [hpad] at hcount
  have hmch := (collision_family_majority (t := t) C.result x hm
    ((value a:ℚ)/value b) ((value c:ℚ)/value e) (by positivity) horder hfamily hA).2
  simpa only [count,hcount,Rat.cast_div,Rat.cast_natCast,τ] using hmch

end SmoothEntropyRelease.BinaryArithmetic
