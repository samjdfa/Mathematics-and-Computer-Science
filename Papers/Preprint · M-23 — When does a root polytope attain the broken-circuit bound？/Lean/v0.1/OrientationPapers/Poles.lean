import Std
/-! Root polytopes, Section 8, Theorem E.
We work from the displayed coefficient formula. A polynomial is represented
by its coefficients (including infinitely many trailing zeros). The proof
does not assume the degree in comparing two profiles. -/
namespace Papers.Poles

abbrev Poly := Nat → Nat

def Below (p q : Poly) := ∀ j, p j ≤ q j
def Strict (p q : Poly) := Below p q ∧ ∃ j, p j < q j

theorem chain {p q r} (a : Below p q) (b : Below q r) : Below p r :=
  fun i => Nat.le_trans (a i) (b i)

theorem strans {p q r} (a : Strict p q) (b : Below q r) : Strict p r := by
  obtain ⟨le,i,h⟩ := a
  exact ⟨chain le b, i, Nat.lt_of_lt_of_le h (b i)⟩

theorem not_back {p q} (h : Strict p q) : ¬ Below q p := by
  obtain ⟨_,i,lt⟩ := h
  exact fun b => Nat.not_lt_of_ge (b i) lt

/-- Multiply by 1+t. -/
def step (p : Poly) : Poly
  | 0 => p 0
  | i+1 => p (i+1) + p i

def lift : Nat → Poly → Poly
  | 0, p => p
  | n+1, p => step (lift n p)

theorem lift_next (n : Nat) (p : Poly) : lift (n+1) p = lift n (step p) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

theorem lift_strict {p q : Poly} (h : Strict p q) (n : Nat) :
    Strict (lift n p) (lift n q) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨le,j,lt⟩ := ih
    constructor
    · intro i
      cases i with
      | zero => exact le 0
      | succ i => exact Nat.add_le_add (le _) (le _)
    · refine ⟨j, ?_⟩
      cases j with
      | zero => exact lt
      | succ j => exact Nat.add_lt_add_of_lt_of_le lt (le j)

/-- b is the number of arms which are not directed paths. -/
def core (b d : Nat) : Poly
  | 0 => 1
  | 1 => b
  | 2 => b + d
  | _ => 0

def profile (m d : Nat) : Nat → Poly
  | 0 => fun i => if i = 0 then 1 else if i = 1 then m-1 else 0
  | r+1 => lift r (core (m-(r+1)) d)

theorem adjacent (m d s : Nat) (h : s+2 ≤ m) :
    Strict (profile m d s) (profile m d (s+1)) := by
  cases s with
  | zero =>
    constructor
    · intro i
      match i with
      | 0 | 1 | 2 | _+3 => simp [profile, lift, core]
    · exact ⟨2, by simp [profile,lift,core]; omega⟩
  | succ r =>
    simp only [profile, lift_next r]
    apply lift_strict
    constructor
    · intro i
      match i with
      | 0 | 1 | 2 | 3 | _+4 => simp [core, step] <;> omega
    · exact ⟨3, by simp [core, step]; omega⟩

theorem uphill (m d s t : Nat) (a : s < t) (b : t < m) :
    Strict (profile m d s) (profile m d t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    have h := adjacent m d t (by omega)
    by_cases e : s = t
    · subst s; exact h
    · exact strans (ih (by omega) (by omega)) h.1

theorem extra (m s : Nat) (hs : 0 < s) :
    Strict (profile m 0 s) (profile m 1 s) := by
  cases s with
  | zero => omega
  | succ r =>
    apply lift_strict
    constructor
    · intro i
      match i with
      | 0 | 1 | 2 | _+3 => simp [core]
    · exact ⟨2, by simp [core]⟩

theorem last_acyclic (n : Nat) :
    Strict (profile (n+2) 0 (n+2)) (profile (n+2) 0 (n+1)) := by
  simp only [profile, lift_next n]
  apply lift_strict
  constructor
  · intro i
    match i with
    | 0 | 1 | 2 | 3 | _+4 => simp [step,core] <;> omega
  · exact ⟨2, by simp [step,core]; omega⟩

/-- Acyclic profiles have a unique maximizing parameter s=m-1. -/
theorem acyclic_peak (m s : Nat) (hm : 3 ≤ m) (hs : s ≤ m) (hne : s ≠ m-1) :
    Strict (profile m 0 s) (profile m 0 (m-1)) := by
  by_cases h : s < m-1
  · exact uphill _ _ _ _ h (by omega)
  have he : s = m := by omega
  subst s
  obtain ⟨n,hn⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
  subst m
  exact last_acyclic n

private theorem top (n : Nat) :
    ∀ i, n+3 ≤ i → lift n (core 1 1) i = 0 ∧
      (i = n+3 → lift n (step (core 0 1)) i = 1) ∧
      (i > n+3 → lift n (step (core 0 1)) i = 0) := by
  induction n with
  | zero =>
    intro i hi
    match i with
    | 0 | 1 | 2 => omega
    | 3 | _+4 => simp [lift, step, core]
  | succ n ih =>
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have x := ih i (by omega)
      have y := ih (i+1) (by omega)
      simp only [lift, step]
      constructor
      · rw [x.1, y.1]
      constructor
      · intro he
        rw [y.2.2 (by omega), x.2.1 (by omega)]
      · intro he
        rw [y.2.2 (by omega), x.2.2 (by omega)]

private theorem second (n : Nat) :
    let a := lift n (core 1 1)
    let b := lift n (step (core 0 1))
    a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp only [lift,step] at *
    simp only [Nat.zero_add, show (1:Nat)+1 = 2 from rfl] at *
    omega

theorem crossing (m : Nat) (hm : 3 ≤ m) :
    ¬ Below (profile m 1 (m-1)) (profile m 1 m) ∧
    ¬ Below (profile m 1 m) (profile m 1 (m-1)) := by
  obtain ⟨n,hn⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
  subst m
  rw [show n+2-1 = n+1 from rfl, profile, profile, lift_next n,
      show n+2-(n+1) = 1 by omega, Nat.sub_self]
  constructor
  · intro h
    have := h 2
    have hs := (second n).2.2
    omega
  · intro h
    have := h (n+3)
    have ht := top n (n+3) (by omega)
    have he := ht.2.1 rfl
    omega

/-- Feasible pairs (s,delta) for m arms, with s=0 included. -/
def Feasible (m d s : Nat) := s ≤ m ∧ (d = 0 ∨ (d = 1 ∧ 2 ≤ s))

def Maximal (m d s : Nat) := Feasible m d s ∧
  ∀ d' s', Feasible m d' s' → Below (profile m d s) (profile m d' s') →
    Below (profile m d' s') (profile m d s)

theorem covered (m d s : Nat) (hm : 3 ≤ m) (ok : Feasible m d s) :
    (d = 1 ∧ (s = m-1 ∨ s = m)) ∨ Strict (profile m d s) (profile m 1 (m-1)) := by
  rcases ok with ⟨le, rfl|⟨rfl,_⟩⟩
  · right
    have e := extra m (m-1) (by omega)
    by_cases h : s = m-1
    · subst s; exact e
    · exact strans (acyclic_peak m s hm le h) e.1
  · by_cases h : s = m-1 ∨ s = m
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr (uphill _ _ _ _ (by omega) (by omega))

theorem unrestricted_maxima (m d s : Nat) (hm : 3 ≤ m) :
    Maximal m d s ↔ d = 1 ∧ (s = m-1 ∨ s = m) := by
  have ha : Feasible m 1 (m-1) := by unfold Feasible; omega
  have hb : Feasible m 1 m := by unfold Feasible; omega
  obtain ⟨ab,ba⟩ := crossing m hm
  constructor
  · rintro ⟨ok,topH⟩
    rcases covered m d s hm ok with h | h
    · exact h
    · exact False.elim (not_back h (topH _ _ ha h.1))
  · rintro ⟨rfl,rfl|rfl⟩
    · refine ⟨ha,?_⟩
      intro d' s' ok le
      rcases covered m d' s' hm ok with ⟨rfl,rfl|rfl⟩|h
      · exact le
      · exact False.elim (ab le)
      · exact h.1
    · refine ⟨hb,?_⟩
      intro d' s' ok le
      rcases covered s d' s' hm ok with ⟨rfl,rfl|rfl⟩|h
      · exact False.elim (ba le)
      · exact le
      · exact False.elim (ba (chain le h.1))

theorem no_greatest (m : Nat) (hm : 3 ≤ m) :
    ¬ ∃ d s, Feasible m d s ∧
      ∀ e r, Feasible m e r → Below (profile m e r) (profile m d s) := by
  rintro ⟨d,s,h,g⟩
  have ha := g 1 (m-1) (by unfold Feasible; omega)
  have hb := g 1 m (by unfold Feasible; omega)
  obtain ⟨ab,ba⟩ := crossing m hm
  rcases covered m d s hm h with ⟨rfl,rfl|rfl⟩|lt
  · exact ba hb
  · exact ab ha
  · exact not_back lt ha

def vector (m d s : Nat) := (List.range (m+2)).map (profile m d s)
theorem three_arms :
    vector 3 0 2 = [1,2,2,1,0] ∧ vector 3 1 2 = [1,2,3,2,0] ∧
    vector 3 1 3 = [1,2,2,2,1] := by decide
end Papers.Poles
