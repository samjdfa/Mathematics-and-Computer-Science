import SmoothEntropyRelease.SubcubeGates

namespace SmoothEntropyRelease

def bigRank : (n : ℕ) → BitStrings n → ℕ
  | 0,_ => 0
  | n+1,x => (if x 0=0 then 0 else 2^n)+bigRank n (fun j => x j.succ)

theorem bigRank_lt (n : ℕ) (x : BitStrings n) : bigRank n x<2^n := by
  induction n with
  | zero => simp [bigRank]
  | succ n ih =>
    have ht := ih (fun j => x j.succ)
    rw [bigRank,pow_succ]; split <;> omega

@[simp] theorem bigRank_zero (n : ℕ) : bigRank n (fun _ => 0)=0 := by
  induction n <;> simp_all [bigRank]

theorem bigRank_injective (n : ℕ) : Function.Injective (bigRank n) := by
  induction n with
  | zero => intro x y _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro x y he
    let xt := fun j : Fin n => x j.succ
    let yt := fun j : Fin n => y j.succ
    have hx := bigRank_lt n xt
    have hy := bigRank_lt n yt
    have one : ∀ a : F₂, a≠0 → a=1 := by decide
    change (if x 0=0 then 0 else 2^n)+bigRank n xt=
      (if y 0=0 then 0 else 2^n)+bigRank n yt at he
    have hh : x 0=y 0 := by
      by_cases h₁ : x 0=0 <;> by_cases h₂ : y 0=0 <;> simp [h₁,h₂] at he
      · exact h₁.trans h₂.symm
      · omega
      · omega
      · exact (one _ h₁).trans (one _ h₂).symm
    rw [hh] at he
    have ht := ih (Nat.add_left_cancel he)
    funext i
    exact Fin.cases hh (fun j => congrFun ht j) i

def rankTailIndex {n : ℕ} (i : Fin (2^(n+1))) : Fin (2^n) :=
  if h : i.val<2^n then ⟨i.val,h⟩ else
    ⟨i.val-2^n,by have hi := i.isLt; rw [pow_succ] at hi; omega⟩

def rankDigits : (n : ℕ) → Fin (2^n) → BitStrings n
  | 0,_ => fun i => Fin.elim0 i
  | n+1,i => Fin.cons (if i.val<2^n then 0 else 1) (rankDigits n (rankTailIndex i))

theorem rankDigits_value (n : ℕ) (i : Fin (2^n)) : bigRank n (rankDigits n i)=i.val := by
  induction n with
  | zero => have hi := i.isLt; simp [bigRank] at *; omega
  | succ n ih =>
    simp only [rankDigits,bigRank,Fin.cons_zero,Fin.cons_succ,ih]
    by_cases h : i.val<2^n <;> simp [rankTailIndex,h] <;> omega

def bigRankEquiv (n : ℕ) : BitStrings n ≃ Fin (2^n) where
  toFun x := ⟨bigRank n x,bigRank_lt n x⟩
  invFun := rankDigits n
  left_inv x := bigRank_injective n (rankDigits_value n ⟨bigRank n x,bigRank_lt n x⟩)
  right_inv i := Fin.ext (rankDigits_value n i)

theorem executeGates_join (a b : List BinaryGate) (s : List F₂) :
    (executeGates (a++b) s).1=(executeGates b (executeGates a s).1).1 := by
  induction a generalizing s with
  | nil => rfl
  | cons g a ih => exact ih ((gateStep s g).1::s)

theorem executeGates_prefix (a : List BinaryGate) (s : List F₂) :
    ∃ p, p.length=a.length ∧ (executeGates a s).1=p++s := by
  induction a generalizing s with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons g a ih =>
    obtain ⟨p,hp,he⟩ := ih ((gateStep s g).1::s)
    exact ⟨p++[(gateStep s g).1],by simp [hp],by simpa [executeGates] using he⟩

/-- The suffix has already produced its comparison flag at address zero.
With the high input at address k these templates compute OR or AND. -/
def compareHigh (useOr : Bool) (k : ℕ) : List BinaryGate :=
  if useOr then [.product 0 k,.sum 1 (k+1),.sum 0 1] else [.product 0 k]

def asFieldBit (P : Prop) [Decidable P] : F₂ := if P then 1 else 0

theorem compareHigh_value (s : List F₂) (k : ℕ) (u : Bool) :
    (readWire (executeGates (compareHigh u k) s).1 0).1=
      asFieldBit (if u then (readWire s 0).1≠0 ∨ (readWire s k).1≠0
        else (readWire s 0).1≠0 ∧ (readWire s k).1≠0) := by
  have hOr : ∀ a b : F₂, a+b+a*b=asFieldBit (a≠0 ∨ b≠0) := by decide
  have hAnd : ∀ a b : F₂, a*b=asFieldBit (a≠0 ∧ b≠0) := by decide
  cases u
  · simpa [compareHigh,executeGates,gateStep,readWire] using hAnd (readWire s 0).1 (readWire s k).1
  · simpa [compareHigh,executeGates,gateStep,readWire] using hOr (readWire s 0).1 (readWire s k).1

def thresholdGates : (n offset J : ℕ) → List BinaryGate
  | 0,_,J => if J=0 then [.one] else [.sum 0 0]
  | n+1,offset,J =>
    let low := J≤2^n
    let tail := thresholdGates n (offset+1) (if low then J else J-2^n)
    tail++compareHigh (decide low) (tail.length+offset)

theorem thresholdGates_size (n offset J : ℕ) : (thresholdGates n offset J).length≤3*n+1 := by
  induction n generalizing offset J with
  | zero => by_cases h : J=0 <;> simp [thresholdGates,h]
  | succ n ih =>
    by_cases h : J≤2^n <;> simp [thresholdGates,compareHigh,h] <;>
      first | have := ih (offset+1) J; omega | have := ih (offset+1) (J-2^n); omega

theorem thresholdGates_value (n offset J : ℕ) (s : List F₂) (x : BitStrings n)
    (hx : ∀ i, (readWire s (offset+i.val)).1=x i) (hJ : J≤2^n) :
    (readWire (executeGates (thresholdGates n offset J) s).1 0).1=asFieldBit (J≤bigRank n x) := by
  induction n generalizing offset J with
  | zero =>
    have hz : ∀ a : F₂, a+a=0 := by decide
    by_cases h : J=0 <;> simp [thresholdGates,h,bigRank,gateStep,executeGates,readWire,asFieldBit,hz]
  | succ n ih =>
    let xt := fun i : Fin n => x i.succ
    let K := if J≤2^n then J else J-2^n
    let code := thresholdGates n (offset+1) K
    have hK : K≤2^n := by dsimp [K]; rw [pow_succ] at hJ; split <;> omega
    have hh := ih (offset+1) K xt (fun i => by
      simpa [xt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hx i.succ) hK
    obtain ⟨p,hp,he⟩ := executeGates_prefix code s
    have htop : (readWire (executeGates code s).1 (code.length+offset)).1=x 0 := by
      rw [he,←hp,readWire_append_suffix]; simpa using hx 0
    change (readWire (executeGates (code++compareHigh (decide (J≤2^n)) (code.length+offset)) s).1 0).1=_
    rw [executeGates_join,compareHigh_value,htop]
    change (readWire (executeGates code s).1 0).1=asFieldBit (K≤bigRank n xt) at hh
    rw [hh]
    have hlt := bigRank_lt n xt
    change _=asFieldBit (J≤(if x 0=0 then 0 else 2^n)+bigRank n xt)
    by_cases hl : J≤2^n <;> by_cases hz : x 0=0 <;> by_cases hs : K≤bigRank n xt <;>
      simp [asFieldBit,hl,hz,hs,K] at * <;> omega

def flagPairs (N g : ℕ) := List.ofFn (fun i : Fin N => (0,g+i.val))

def thresholdMaskCircuit (N J : ℕ) : GateSampler N N :=
  let gs := thresholdGates N 0 J
  ⟨gs++parallelProducts (flagPairs N gs.length) 0,fun i => N-1-i.val⟩

theorem thresholdMaskCircuit_size (N J : ℕ) : (thresholdMaskCircuit N J).gates.length≤4*N+1 := by
  have h := thresholdGates_size N 0 J
  simp [thresholdMaskCircuit,parallelProducts_length,flagPairs]
  omega

theorem thresholdMaskCircuit_result (N J : ℕ) (hJ : J≤2^N) (x : BitStrings N) :
    (thresholdMaskCircuit N J).result x=if bigRank N x<J then (fun _ => 0) else x := by
  let gs := thresholdGates N 0 J
  let s := List.ofFn x
  let store := (executeGates gs s).1
  have flag : (readWire store 0).1=asFieldBit (J≤bigRank N x) :=
    thresholdGates_value N 0 J s x (fun i => by simpa [s] using readWire_seed x i) hJ
  obtain ⟨p,hp,he⟩ := executeGates_prefix gs s
  have old (i : Fin N) : (readWire store (gs.length+i.val)).1=x i := by
    change (readWire (executeGates gs s).1 _).1=_
    rw [he,←hp,readWire_append_suffix]; exact readWire_seed x i
  let out := List.ofFn fun i : Fin N => asFieldBit (J≤bigRank N x)*x i
  have hout : productOutputs store (flagPairs N gs.length)=out := by
    simp [productOutputs,flagPairs,List.map_ofFn,out,flag,old]
  have hr := parallelProducts_result store [] (flagPairs N gs.length)
  funext i
  change (readWire (executeGates (gs++parallelProducts (flagPairs N gs.length) 0) s).1 (N-1-i.val)).1=_
  rw [executeGates_join,show (executeGates gs s).1=store from rfl]
  simp only [List.length_nil,List.nil_append] at hr
  rw [hr,hout]
  let j : Fin (out.reverse++store).length := ⟨N-1-i.val,by simp [out]; have := i.isLt; omega⟩
  rw [show N-1-i.val=j.val from rfl,readWire_at _ j]
  have hj : j.val<out.reverse.length := by dsimp [j,out]; simp; have := i.isLt; omega
  have hi : N-1-(N-1-i.val)=i.val := by have := i.isLt; omega
  by_cases h : bigRank N x<J <;>
    simp [List.get_eq_getElem,List.getElem_append_left hj,List.getElem_reverse,out,j,hi,
      h,asFieldBit,show (J≤bigRank N x) ↔ ¬bigRank N x<J by omega]

end SmoothEntropyRelease
