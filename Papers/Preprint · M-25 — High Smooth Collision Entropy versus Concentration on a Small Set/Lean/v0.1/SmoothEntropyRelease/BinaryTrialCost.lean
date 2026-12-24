import SmoothEntropyRelease.BinaryCollisionTrial

namespace SmoothEntropyRelease.BinaryArithmetic

/-- Straight-line binary arithmetic on the six tapes D,S,T,u,v,h. -/
inductive WordExpr where
  | var (i : Fin 6)
  | one
  | add (a b : WordExpr)
  | mul (a b : WordExpr)
  | sub (a b : WordExpr)
  | largest (a b : WordExpr)

namespace WordExpr

def eval (env : Fin 6 → Word) : WordExpr → Word
  | .var i => env i
  | .one => [true]
  | .add a b => plus (a.eval env) (b.eval env)
  | .mul a b => times (a.eval env) (b.eval env)
  | .sub a b => minus (a.eval env) (b.eval env)
  | .largest a b =>
    let x := a.eval env
    let y := b.eval env
    if atMost x y then y else x

def widthFactor : WordExpr → ℕ
  | .var _ | .one => 1
  | .add a b | .sub a b | .largest a b => a.widthFactor+b.widthFactor+1
  | .mul a b => a.widthFactor+2*b.widthFactor

def costFactor : WordExpr → ℕ
  | .var _ | .one => 1
  | .add a b | .sub a b | .largest a b | .mul a b =>
    a.costFactor+b.costFactor+(b.widthFactor+1)*(a.widthFactor+2*b.widthFactor+6)

/-- A leaf is scanned when it is read. Addition, borrow and comparison
scan through the longer argument, including its end marker. -/
def visits (env : Fin 6 → Word) : WordExpr → ℕ
  | .var i => (env i).length+1
  | .one => 2
  | .mul a b => a.visits env+b.visits env+timesVisits (a.eval env) (b.eval env)
  | .add a b | .sub a b | .largest a b =>
    a.visits env+b.visits env+(max (a.eval env).length (b.eval env).length+1)

theorem eval_width (e : WordExpr) (env : Fin 6 → Word) {L : ℕ} (hL : 1≤L)
    (henv : ∀ i, (env i).length≤L) : (e.eval env).length≤e.widthFactor*L := by
  induction e with
  | var i => simpa [eval,widthFactor] using henv i
  | one => simpa [eval,widthFactor] using hL
  | add a b ha hb =>
    simp only [eval,plus_width,widthFactor,Nat.add_mul,Nat.one_mul]
    omega
  | sub a b ha hb =>
    have hs := (subWith_spec (a.eval env) (b.eval env) false).1
    simp only [eval,minus,widthFactor,Nat.add_mul,Nat.one_mul]
    split <;> simp_all <;> omega
  | largest a b ha hb =>
    simp only [eval,widthFactor,Nat.add_mul,Nat.one_mul]; split <;> omega
  | mul a b ha hb =>
    exact (times_width _ _).trans (by simp only [widthFactor,Nat.add_mul,Nat.mul_assoc]; omega)

theorem visits_bound (e : WordExpr) (env : Fin 6 → Word) {L : ℕ} (hL : 2≤L)
    (henv : ∀ i, (env i).length+1≤L) : e.visits env≤e.costFactor*L^2 := by
  have hL₁ : 1≤L := by omega
  have hL₂ : L≤L^2 := by nlinarith [Nat.mul_le_mul_left L hL₁]
  have hw (a : WordExpr) := eval_width a env hL₁ (fun i => (Nat.le_succ _).trans (henv i))
  have localCost (a b : WordExpr) :
      let A := a.widthFactor
      let B := b.widthFactor
      let x := a.eval env
      let y := b.eval env
      let cap := (B+1)*(A+2*B+6)*L^2
      max x.length y.length+1 ≤ cap ∧ timesVisits x y≤cap := by
    intro A B x y cap
    have hx : x.length≤A*L := hw a
    have hy : y.length≤B*L := hw b
    have hc : x.length+2*y.length+4≤(A+2*B+6)*L := by
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]; omega
    have hfact := Nat.mul_le_mul hy hc
    have hcap : (B*L)*((A+2*B+6)*L)+(A+2*B+6)*L^2=cap := by dsimp [cap]; ring
    have hpad : (A+2*B+6)*L ≤ (A+2*B+6)*L^2 := Nat.mul_le_mul_left _ hL₂
    have hs := timesVisits_bound x y
    constructor <;> omega
  induction e with
  | var i => simpa [visits,costFactor] using (henv i).trans hL₂
  | one => simpa [visits,costFactor] using hL.trans hL₂
  | add a b ha hb | sub a b ha hb | largest a b ha hb =>
    have hc := (localCost a b).1
    simp only [visits,costFactor,Nat.add_mul]
    omega
  | mul a b ha hb =>
    have hc := (localCost a b).2
    simp only [visits,costFactor,Nat.add_mul]
    omega

end WordExpr

def trialComparands : WordExpr × WordExpr :=
  let D := WordExpr.var 0
  let S := WordExpr.var 1
  let T := WordExpr.var 2
  let U := WordExpr.var 3
  let V := WordExpr.var 4
  let H := WordExpr.var 5
  let base := S.mul V
  let den := D.mul base
  let z := base.largest (D.mul ((H.mul V).sub (S.mul U)))
  let e := den.sub z
  let other := D.sub .one
  (T.mul ((other.mul (z.mul z)).add (e.mul e)),other.mul (den.mul den))

def trialEnv (m N t : ℕ) (u v h : Word) : Fin 6 → Word :=
  ![powerOfTwo m,powerOfTwo N,powerOfTwo t,u,v,h]

theorem trialComparands_eval (m N t : ℕ) (u v h : Word) :
    let env := trialEnv m N t u v h
    atMost (trialComparands.1.eval env) (trialComparands.2.eval env)=collisionTrial m N t u v h := rfl

def compareVisits (a b : WordExpr) (env : Fin 6 → Word) :=
  a.visits env+b.visits env+max (a.eval env).length (b.eval env).length+1

theorem compareVisits_bound (a b : WordExpr) (env : Fin 6 → Word) {L : ℕ}
    (hL : 2≤L) (he : ∀ i, (env i).length+1≤L) :
    compareVisits a b env≤(a.costFactor+b.costFactor+a.widthFactor+b.widthFactor+1)*L^2 := by
  have ha := a.visits_bound env hL he
  have hb := b.visits_bound env hL he
  have h : L≤L^2 := by nlinarith [Nat.mul_le_mul_left L (by omega : 1≤L)]
  have hw (c : WordExpr) := (c.eval_width env (by omega) (fun i => (Nat.le_succ _).trans (he i))).trans
    (Nat.mul_le_mul_left c.widthFactor h)
  have xa := hw a
  have xb := hw b
  simp only [compareVisits,Nat.add_mul,Nat.one_mul]
  omega

/-- The constant depends only on the fixed expression, and the bound
is quadratic in the binary word widths, even for unreduced radii. -/
theorem collision_trial_quadratic :
    ∃ K : ℕ, ∀ (m N t : ℕ) (u v h : Word),
      let env := trialEnv m N t u v h
      let L := m+N+t+u.length+v.length+h.length+3
      compareVisits trialComparands.1 trialComparands.2 env ≤ K*L^2 := by
  refine ⟨_,?_⟩
  intro m N t u v h env L
  apply compareVisits_bound _ _ env (by dsimp [L]; omega)
  intro i
  fin_cases i <;> simp [env,trialEnv,L] <;> omega

end SmoothEntropyRelease.BinaryArithmetic
