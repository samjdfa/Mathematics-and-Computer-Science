import OrientationPapers.ContractibleCone
import OrientationPapers.MonomialLinks

namespace Papers.StressChase

/-- After splitting by the exterior factors from the kernel and
the symmetric multidegree, the differential acts independently in
each summand. -/
def CoordinateChain.parallel {I : Type} (C : I → CoordinateChain) : CoordinateChain where
  basis n := Σ i, (C i).basis n
  boundary n x ij := (C ij.1).boundary n (fun j => x ⟨ij.1,j⟩) ij.2
  zero := by intro n; funext ij; exact congrFun ((C ij.1).zero n) ij.2
  sub := by
    intro n x y
    funext ij
    exact congrFun ((C ij.1).sub n (fun j => x ⟨ij.1,j⟩) (fun j => y ⟨ij.1,j⟩)) ij.2
  sq := by
    intro n x
    funext ij
    exact congrFun ((C ij.1).sq n (fun j => x ⟨ij.1,j⟩)) ij.2

theorem CoordinateChain.parallel_exact {I : Type} (C : I → CoordinateChain) (n : ℕ)
    (summands : ∀ i, ExactAt (C i).asChain n) :
    ExactAt (CoordinateChain.parallel C).asChain n := by
  classical
  cases n with
  | zero =>
    intro x
    have pre (i : I) : ∃ y, (C i).boundary 0 y = fun j => x ⟨i,j⟩ :=
      summands i (fun j => x ⟨i,j⟩)
    choose f h using pre
    exact ⟨fun ij => f ij.1 ij.2, funext fun ij => congrFun (h ij.1) ij.2⟩
  | succ n =>
    intro x closed
    have pre (i : I) : ∃ y, (C i).boundary (n+1) y = fun j => x ⟨i,j⟩ := by
      apply summands i (fun j => x ⟨i,j⟩)
      exact funext fun j => congrFun closed ⟨i,j⟩
    choose f h using pre
    exact ⟨fun ij => f ij.1 ij.2, funext fun ij => congrFun (h ij.1) ij.2⟩

/-- A degreewise chain isomorphism transports the concrete exactness
calculation to the coordinate choices made on each face. -/
structure ChainIso (A B : Chain) where
  forward : Map A B
  inverse : Map B A
  left : ∀ n a, inverse.toFun n (forward.toFun n a) = a
  right : ∀ n b, forward.toFun n (inverse.toFun n b) = b

theorem ChainIso.transfer_exact {A B : Chain} (I : ChainIso A B) (n : ℕ)
    (exact : ExactAt A n) : ExactAt B n := by
  cases n with
  | zero =>
    intro x
    obtain ⟨y, hy⟩ := exact (I.inverse.toFun 0 x)
    exact ⟨I.forward.toFun 1 y, by rw [I.forward.comm, hy, I.right]⟩
  | succ n =>
    intro x closed
    have cyc : A.d n (I.inverse.toFun (n+1) x) = A.zero n := by
      rw [I.inverse.comm, closed, I.inverse.zero]
    obtain ⟨y, hy⟩ := exact (I.inverse.toFun (n+1) x) cyc
    exact ⟨I.forward.toFun (n+2) y, by rw [I.forward.comm, hy, I.right]⟩

/-- The proof channel between the monomial split and the global
stress-kernel calculation. No extra exactness loses a degree beyond
the length of the exterior/symmetric resolution. -/
theorem resolution_from_monomial_links {A : Chain} (d n : ℕ)
    (build : ∃ (complex : Nat → Chain),
      (∀ k ≤ n, ∃ (I : Type) (summands : I → CoordinateChain),
        ChainIso (CoordinateChain.parallel summands).asChain (complex k) ∧
        ∀ i j, j < d → ExactAt (summands i).asChain j) ∧
      ((∀ k ≤ n, ∀ j < d, ExactAt (complex k) j) → Resolution d n A)) :
    ∀ j, j+n < d → ExactAt A j := by
  obtain ⟨complex, split, resolve⟩ := build
  have exact (k : ℕ) (hk : k ≤ n) (j : ℕ) (hj : j < d) : ExactAt (complex k) j := by
    obtain ⟨I, summands, iso, components⟩ := split k hk
    exact iso.transfer_exact j (CoordinateChain.parallel_exact summands j
      (fun i => components i j hj))
  exact resolution_vanishing (resolve exact)

end Papers.StressChase
