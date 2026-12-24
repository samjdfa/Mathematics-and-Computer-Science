import OrientationPapers.PoleCounts
namespace Papers.Poles

/-- Sum through degree d, including both endpoints. -/
def sumThrough (p : Poly) : Nat → Nat
  | 0 => p 0
  | d+1 => sumThrough p d + p (d+1)

theorem sum_step (p : Poly) (d : Nat) :
    sumThrough (step p) (d+1)=sumThrough p (d+1)+sumThrough p d := by
  induction d with
  | zero => simp [sumThrough,step]; omega
  | succ d ih =>
    rw [sumThrough,ih,step,sumThrough,sumThrough]
    have : sumThrough p (d+1) = sumThrough p d + p (d+1) := rfl
    omega

theorem ends (r b δ j : Nat) (h : r+2 < j) : lift r (core b δ) j=0 := by
  induction r generalizing j with
  | zero => match j with
    | 0 | 1 | 2 => omega
    | _+3 => rfl
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j => rw [lift,step,ih _ (by omega),ih _ (by omega)]

theorem sum_lift (r b δ : Nat) :
    sumThrough (lift r (core b δ)) (r+2)=2^r*(1+2*b+δ) := by
  induction r with
  | zero => simp [lift,core,sumThrough]; omega
  | succ r ih =>
    rw [lift,show r+1+2=r+2+1 from rfl,sum_step,sumThrough,
      ends _ _ _ _ (by omega),ih,Nat.pow_succ,Nat.mul_comm (2^r) 2,Nat.mul_assoc]
    omega

theorem maximal_volumes (m : Nat) (hm : m≥3) :
    sumThrough (profile m 1 (m-1)) m = 2^m ∧
    sumThrough (profile m 1 m) (m+1) = 2^m ∧
    (∀ j, m<j → profile m 1 (m-1) j=0) ∧
    (∀ j, m+1<j → profile m 1 m j=0) := by
  obtain ⟨r,rfl⟩ : ∃ r, m=r+2 := ⟨m-2,by omega⟩
  rw [show r+2-1=r+1 from rfl,profile,profile,Nat.sub_self,show r+2-(r+1)=1 by omega]
  rw [sum_lift,sum_lift (r+1),Nat.pow_succ,Nat.pow_succ]
  exact ⟨by omega,by omega,ends _ _ _,ends _ _ _⟩

end Papers.Poles
