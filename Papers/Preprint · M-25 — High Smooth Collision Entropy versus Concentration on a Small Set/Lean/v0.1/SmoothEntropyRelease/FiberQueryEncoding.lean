import SmoothEntropyRelease.FiberOracleMachine
import SmoothEntropyRelease.CountingPaths

namespace SmoothEntropyRelease

abbrev BitReader (A : Type) := List Bool → Option (A × List Bool)

def readerPure {A : Type} (a : A) : BitReader A := fun s => some (a,s)

def readerBind {A B : Type} (r : BitReader A) (f : A → BitReader B) : BitReader B := fun s => do
  let (x,t) ← r s
  f x t

def getBit : BitReader Bool
  | [] => none
  | b::s => some (b,s)

def getUnary : BitReader ℕ
  | [] => none
  | false::s => some (0,s)
  | true::s => (getUnary s).map fun p => (p.1+1,p.2)

def putUnary (n : ℕ) := List.replicate n true++[false]

@[simp] theorem getUnary_put (n : ℕ) (s : List Bool) :
    getUnary (putUnary n++s)=some (n,s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (getUnary (putUnary n++s)).map _=_
    rw [ih]; rfl

theorem getUnary_length {s r : List Bool} {n : ℕ} (h : getUnary s=some (n,r)) :
    s.length=n+1+r.length := by
  induction s generalizing n r with
  | nil => simp [getUnary] at h
  | cons b s ih =>
    cases b
    · simp [getUnary] at h; obtain ⟨rfl,rfl⟩ := h; simp
    · cases ht : getUnary s with
      | none => simp [getUnary,ht] at h
      | some p =>
        rcases p with ⟨j,t⟩
        simp [getUnary,ht] at h
        obtain ⟨rfl,rfl⟩ := h
        have := ih ht
        simp; omega

def getList {A : Type} (r : BitReader A) : ℕ → BitReader (List A)
  | 0 => readerPure []
  | n+1 => readerBind r fun a => readerBind (getList r n) fun v => readerPure (a::v)

theorem getList_put {A : Type} (r : BitReader A) (put : A → List Bool)
    (h : ∀ a s, r (put a++s)=some (a,s)) (l : List A) (s : List Bool) :
    getList r l.length (l.flatMap put++s)=some (l,s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [getList,List.flatMap_cons,List.append_assoc,readerBind,h,ih,readerPure]

def getVector {A : Type} (r : BitReader A) : (n : ℕ) → BitReader (Fin n → A)
  | 0 => readerPure (fun i => Fin.elim0 i)
  | n+1 => readerBind r fun a => readerBind (getVector r n) fun v => readerPure (Fin.cons a v)

def putVector {A : Type} (put : A → List Bool) : (n : ℕ) → (Fin n → A) → List Bool
  | 0,_ => []
  | n+1,f => put (f 0)++putVector put n (fun i => f i.succ)

theorem getVector_put {A : Type} (r : BitReader A) (put : A → List Bool)
    (h : ∀ a s, r (put a++s)=some (a,s)) (n : ℕ) (v : Fin n → A) (s : List Bool) :
    getVector r n (putVector put n v++s)=some (v,s) := by
  induction n generalizing s with
  | zero => simp [getVector,putVector,readerPure,Subsingleton.elim (fun i : Fin 0 => (Fin.elim0 i : A)) v]
  | succ n ih =>
    have he : Fin.cons (v 0) (fun i => v i.succ)=v := funext fun i => Fin.cases rfl (fun _ => rfl) i
    simp [getVector,putVector,List.append_assoc,h,ih,readerBind,readerPure,he]

def putSeedDigit (b : F₂) := [pathBit b]

def getSeedDigit : BitReader F₂ := readerBind getBit (fun b => readerPure (pathBit.symm b))

@[simp] theorem getSeedDigit_put (b : F₂) (s : List Bool) :
    getSeedDigit (putSeedDigit b++s)=some (b,s) := by
  simp [getSeedDigit,putSeedDigit,getBit,readerBind,readerPure]

def putGate : BinaryGate → List Bool
  | .one => [false]
  | .sum a b => true::false::(putUnary a++putUnary b)
  | .product a b => true::true::(putUnary a++putUnary b)

def getGate : BitReader BinaryGate := readerBind getBit fun tag =>
  if tag then readerBind getBit fun op =>
    readerBind getUnary fun a => readerBind getUnary fun b =>
      readerPure (if op then .product a b else .sum a b)
  else readerPure .one

@[simp] theorem getGate_put (g : BinaryGate) (s : List Bool) :
    getGate (putGate g++s)=some (g,s) := by
  cases g <;> simp [getGate,putGate,getBit,readerBind,readerPure,List.append_assoc]

structure FiberQuery where
  N : ℕ
  m : ℕ
  i : ℕ
  j : ℕ
  sampler : GateSampler N m
  label : BitStrings m
  hash : AffineSeed N i

def FiberQuery.yes (q : FiberQuery) :=
  q.j ≤ hashFiberCount (labeledFiber q.sampler.result q.label) q.hash

def putSeed (n : ℕ) := putVector putSeedDigit n
def getSeed (n : ℕ) := getVector getSeedDigit n

@[simp] theorem getSeed_put (n : ℕ) (v : BitStrings n) (s : List Bool) :
    getSeed n (putSeed n v++s)=some (v,s) := getVector_put _ _ getSeedDigit_put _ _ _

def putQuery (q : FiberQuery) :=
  putUnary q.N ++ (putUnary q.m ++ (putUnary q.i ++ (putUnary q.j ++
    (putUnary q.sampler.gates.length ++ (q.sampler.gates.flatMap putGate ++
    (putVector putUnary q.m q.sampler.output ++ (putSeed q.m q.label ++
    (putVector (putSeed q.N) q.i q.hash.1 ++ putSeed q.i q.hash.2))))))))

def getQuery : BitReader FiberQuery :=
  readerBind getUnary fun n => readerBind getUnary fun m =>
  readerBind getUnary fun i => readerBind getUnary fun j => readerBind getUnary fun G =>
  readerBind (getList getGate G) fun gs => readerBind (getVector getUnary m) fun out =>
  readerBind (getSeed m) fun x => readerBind (getVector (getSeed n) i) fun A =>
  readerBind (getSeed i) fun b => readerPure ⟨n,m,i,j,⟨gs,out⟩,x,(A,b)⟩

@[simp] theorem getQuery_put (q : FiberQuery) (s : List Bool) :
    getQuery (putQuery q++s)=some (q,s) := by
  rcases q with ⟨n,m,i,j,⟨gs,outputs⟩,x,A,b⟩
  simp [getQuery,putQuery,readerBind,readerPure,List.append_assoc,getList_put getGate putGate getGate_put,
    getVector_put getUnary putUnary getUnary_put,getVector_put (getSeed n) (putSeed n) (getSeed_put n)]

def putTuple (q : FiberQuery) (w : Fin q.j → BitStrings q.N) := putVector (putSeed q.N) q.j w

theorem putVector_width {A : Type} (put : A → List Bool) (w : ℕ) (h : ∀ x, (put x).length=w)
    (n : ℕ) (v : Fin n → A) : (putVector put n v).length=n*w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [putVector,List.length_append,h,ih,Nat.succ_mul]; omega

theorem putTuple_bits (q : FiberQuery) (w : Fin q.j → BitStrings q.N) :
    (putTuple q w).length=q.j*q.N := by
  apply putVector_width
  intro x
  simpa using putVector_width putSeedDigit 1 (fun _ => rfl) q.N x

def verifyFiberBits (bits witness : List Bool) : Bool :=
  match getQuery bits with
  | some (q,[]) =>
    match getVector (getSeed q.N) q.j witness with
    | some (w,[]) => (checkTuple q.sampler q.label q.hash w).1
    | _ => false
  | _ => false

theorem verifyFiberBits_iff (q : FiberQuery) :
    q.yes ↔ ∃ cert, cert.length=q.j*q.N ∧ verifyFiberBits (putQuery q) cert=true := by
  have hq : getQuery (putQuery q)=some (q,[]) := by simpa using getQuery_put q []
  rw [FiberQuery.yes,fiber_threshold_machine_iff]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨putTuple q w,putTuple_bits _ _,?_⟩
    have ht : getVector (getSeed q.N) q.j (putTuple q w)=some (w,[]) := by
      simpa [putTuple] using getVector_put _ _ (getSeed_put q.N) q.j w []
    simp [verifyFiberBits,hq,ht,hw]
  · rintro ⟨cert,_,hc⟩
    simp only [verifyFiberBits,hq] at hc
    cases ht : getVector (getSeed q.N) q.j cert with
    | none => simp [ht] at hc
    | some p =>
      rcases p with ⟨w,rem⟩
      cases rem <;> simp_all

theorem fiberCertificate_quadratic (q : FiberQuery) :
    q.j*q.N≤(putQuery q).length^2 := by
  have hn : q.N≤(putQuery q).length := by simp [putQuery,putUnary]; omega
  have hj : q.j≤(putQuery q).length := by simp [putQuery,putUnary]; omega
  simpa [pow_two] using Nat.mul_le_mul hj hn

end SmoothEntropyRelease
