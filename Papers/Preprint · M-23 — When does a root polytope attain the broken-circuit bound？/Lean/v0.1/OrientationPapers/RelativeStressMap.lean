import OrientationPapers.ResolutionAssembly
import OrientationPapers.GenericFanPoints

namespace Papers.StressChase

namespace CoordinateChain

variable (A : CoordinateChain)

def kept (flag : Nat → Prop) [DecidablePred flag] {F : Type} (tag : F → Nat) (x : F → Int) : F → Int :=
  fun j => if flag (tag j) then x j else 0

def project (keep : (n : ℕ) → A.basis n → Bool) (n : ℕ) (x : A.basis n → Int) :
    A.basis n → Int := fun i => if keep n i then x i else 0

def discarded (keep : (n : ℕ) → A.basis n → Bool) (n : ℕ) (x : A.basis n → Int) : Prop :=
  ∀ i, keep n i=true → x i=0

theorem project_eq_zero_iff (keep : (n : ℕ) → A.basis n → Bool) (n : ℕ)
    (x : A.basis n → Int) :
    A.project keep n x = (fun _ => 0) ↔ A.discarded keep n x := by
  constructor
  · intro h i yes
    simpa only [project,if_pos yes] using congrFun h i
  · intro h
    funext i
    by_cases yes : keep n i=true <;> simp [project,yes,h]

theorem project_sub (keep : (n : ℕ) → A.basis n → Bool) (n : ℕ)
    (x y : A.basis n → Int) :
    A.project keep n (fun j => x j-y j) =
      fun i => A.project keep n x i-A.project keep n y i := by
  funext i
  by_cases h : keep n i=true <;> simp [project,h]

theorem remove_project (keep : (n : ℕ) → A.basis n → Bool) (n : ℕ) (x : A.basis n → Int) :
    A.discarded keep n (fun j => x j-A.project keep n x j) := by
  intro i yes
  simp [project,yes]

/-- A subcomplex of discarded faces determines a relative chain.
We use zero-extended representatives, so an empty boundary face
and an absent boundary have their ordinary augmented meanings. -/
def relative (keep : (n : ℕ) → A.basis n → Bool)
    (closed : ∀ n u, A.discarded keep (n+1) u → A.discarded keep n (A.boundary n u)) : Chain where
  group n := {x : A.basis n → Int // A.project keep n x=x}
  zero n := ⟨fun _ => 0,by funext i; simp [project]⟩
  sub n x y := ⟨fun i => x.val i-y.val i,by rw [A.project_sub,x.property,y.property]⟩
  sub_zero := by intro n x; apply Subtype.ext; funext i; simp
  sub_self := by intro n x; apply Subtype.ext; funext i; simp
  eq_of_sub_zero := by
    intro n x y h
    apply Subtype.ext
    funext i
    exact Int.sub_eq_zero.mp (congrFun (congrArg Subtype.val h) i)
  d n x := ⟨A.project keep n (A.boundary n x.val),by
    funext i; by_cases h : keep n i=true <;> simp [project,h]⟩
  d_zero := by
    intro n
    apply Subtype.ext
    rw [A.zero]
    funext i
    simp [project]
  d_sub := by
    intro n x y
    apply Subtype.ext
    simp only [A.sub,A.project_sub]
  d_sq := by
    intro n x
    apply Subtype.ext
    let u := A.boundary (n+1) x.val
    have gone := closed n (fun i => u i-A.project keep (n+1) u i)
      (A.remove_project keep (n+1) u)
    rw [A.sub] at gone
    have ph := (A.project_eq_zero_iff keep n _).mpr gone
    rw [A.project_sub,show A.boundary n u=(fun _ => 0) from A.sq n x.val] at ph
    change A.project keep n (A.boundary n (A.project keep (n+1) u)) = (fun _ => 0)
    funext i
    have hi := congrFun ph i
    have hzero : A.project keep n (fun _ => 0) i=0 := by simp [project]
    simp only [hzero,Int.zero_sub] at hi
    omega

theorem relative_project_boundary (keep : (n : ℕ) → A.basis n → Bool)
    (closed : ∀ n u, A.discarded keep (n+1) u → A.discarded keep n (A.boundary n u))
    (n : ℕ) (x : A.basis (n+1) → Int) :
    A.project keep n (A.boundary n (A.project keep (n+1) x)) =
      A.project keep n (A.boundary n x) := by
  have h := (A.project_eq_zero_iff keep n _).mpr (closed n _ (A.remove_project keep (n+1) x))
  rw [A.sub,A.project_sub] at h
  funext i
  have eq := congrFun h i
  exact (Int.sub_eq_zero.mp eq).symm

end CoordinateChain

variable {A B : CoordinateChain}
variable (a : (n : ℕ) → A.basis n → Bool) (b : (n : ℕ) → B.basis n → Bool)
variable (aClosed : ∀ n u, A.discarded a (n+1) u → A.discarded a n (A.boundary n u))
variable (bClosed : ∀ n u, B.discarded b (n+1) u → B.discarded b n (B.boundary n u))

/-- The map of absolute chains descends by discarding exactly the
same whole span components. -/
def relativeMap (F : Map A.asChain B.asChain)
    (sends : ∀ n x, A.discarded a n x → B.discarded b n (F.toFun n x)) :
    Map (A.relative a aClosed) (B.relative b bClosed) where
  toFun n x := ⟨B.project b n (F.toFun n x.val),by
    funext i
    by_cases h : b n i=true <;> simp [CoordinateChain.project,h]⟩
  zero := by
    intro n
    apply Subtype.ext
    change B.project b n (F.toFun n (fun _ => 0))=_
    rw [F.zero]
    funext i; by_cases h : b n i=true <;> simp [CoordinateChain.project,h]
  sub := by
    intro n x y
    apply Subtype.ext
    change B.project b n (F.toFun n (fun i => x.val i-y.val i)) = _
    rw [show F.toFun n (fun i => x.val i-y.val i) =
      fun i => F.toFun n x.val i-F.toFun n y.val i from F.sub n _ _, B.project_sub]
    rfl
  comm := by
    intro n x
    apply Subtype.ext
    let y := A.boundary n x.val
    change B.project b n (B.boundary n (B.project b (n+1) (F.toFun (n+1) x.val))) =
      B.project b n (F.toFun n (A.project a n y))
    rw [B.relative_project_boundary b bClosed, F.comm]
    have eq := (B.project_eq_zero_iff b n _).mpr
      (sends n _ (A.remove_project a n y))
    rw [show F.toFun n (fun i => y i-A.project a n y i) =
      fun j => F.toFun n y j-F.toFun n (A.project a n y) j from F.sub n _ _,B.project_sub] at eq
    funext i
    exact Int.sub_eq_zero.mp (congrFun eq i)

theorem inject_relative (F : Map A.asChain B.asChain)
    (sends : ∀ n x, A.discarded a n x → B.discarded b n (F.toFun n x))
    (keeps : ∀ n x, A.project a n x=x → B.project b n (F.toFun n x)=F.toFun n x)
    (n : ℕ) (inj : Function.Injective (F.toFun n)) :
    Function.Injective ((relativeMap a b aClosed bClosed F sends).toFun n) := by
  intro x y e
  apply Subtype.ext
  apply inj
  have h := congrArg Subtype.val e
  change B.project b n (F.toFun n x.val)=B.project b n (F.toFun n y.val) at h
  rwa [keeps n _ x.property,keeps n _ y.property] at h

theorem relative_stress_injection (F : Map A.asChain B.asChain)
    (sends : ∀ n x, A.discarded a n x → B.discarded b n (F.toFun n x))
    (keeps : ∀ n x, A.project a n x=x → B.project b n (F.toFun n x)=F.toFun n x)
    (d : ℕ) (inj : Function.Injective (F.toFun (d+1))) :
    Kernel (A.relative a aClosed) d ↪ Kernel (B.relative b bClosed) d :=
  kernelEmbedding (relativeMap a b aClosed bClosed F sends) d
    (inject_relative a b aClosed bClosed F sends keeps (d+1) inj)

/-- Matrix coefficients between distinct spans are zero. In each
remaining component, the same linear matrix is used independently
for every exterior coordinate. -/
def matrixTransport {I J Z : Type} (indices : List I) (m : J → I → Int)
    (x : I → Z → Int) (j : J) (z : Z) : Int := (indices.map fun i => m j i*x i z).sum

theorem matrix_transport_discards {I J Z S : Type} (indices : List I)
    (src : I → S) (dst : J → S) (flag : S → Bool) (m : J → I → Int)
    (same : ∀ j i, dst j≠src i → m j i=0)
    (x : I → Z → Int) (zero : ∀ i, flag (src i)=true → ∀ z, x i z=0)
    (j : J) (yes : flag (dst j)=true) (z : Z) :
    matrixTransport indices m x j z=0 := by
  classical
  have each (i : I) : m j i*x i z=0 := by
    by_cases eq : dst j=src i
    · rw [zero i (eq ▸ yes),Int.mul_zero]
    · rw [same j i eq,Int.zero_mul]
  simp [matrixTransport,each]

theorem matrix_transport_keeps {I J Z S : Type} (indices : List I)
    (src : I → S) (dst : J → S) (flag : S → Bool) (m : J → I → Int)
    (same : ∀ j i, dst j≠src i → m j i=0)
    (x : I → Z → Int) (zero : ∀ i, flag (src i)=false → ∀ z, x i z=0)
    (j : J) (no : flag (dst j)=false) (z : Z) :
    matrixTransport indices m x j z=0 := by
  apply matrix_transport_discards indices src dst (fun s => !flag s) m same x
  · intro i h
    exact zero i (by simpa using h)
  · simp [no]

theorem matrix_transport_injective {I J Z : Type} (indices : List I) (m : J → I → Int)
    (scalar : Function.Injective (fun x : I → Int => fun j : J =>
      (indices.map fun i => m j i*x i).sum)) :
    Function.Injective (matrixTransport (Z := Z) indices m) := by
  intro x y eq
  funext i z
  apply congrFun (scalar (x := fun i => x i z) (y := fun i => y i z) ?_) i
  funext j
  exact congrFun (congrFun eq j) z

end Papers.StressChase
