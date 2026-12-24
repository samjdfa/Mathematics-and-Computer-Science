import P1_PrescribedSubsets.Proofs.P1

/-! P1, last paragraph of §2. Add d separate pairs of parallel unit vectors.
On each side a pick is allowed from either the original eight labels or
a new coordinate. The proof rules out trades between different summands. -/
namespace BasisExchange.P1
variable {d : Nat}

abbrev Extra (d : Nat) := Fin d → Prop

/-- On each new coordinate the two holdings cannot contain duplicate
unit vectors. The first clause tests the left, the second tests the right. -/
def separated (X Y : Extra d) : Prop :=
  (∀ i, ¬ (¬ X i ∧ Y i)) ∧ (∀ i, ¬ (X i ∧ ¬ Y i))

def Pick (x x' : Mask) (X X' : Extra d) : Prop :=
  (∃ a, single a ∧ x &&& a = 0 ∧ x' = x ||| a ∧ X' = X) ∨
  (∃ i, ¬ X i ∧ x' = x ∧ ∀ j, X' j ↔ X j ∨ j = i)

/-- A trail in the direct sum. The two picks are made independently. -/
inductive Extended (d : Nat) :
    Nat → Mask → Mask → Extra d → Extra d → Mask → Mask → Extra d → Extra d → Prop
  | stop (x y X Y) : Extended d 0 x y X Y x y X Y
  | next {n x y x' y' X Y X' Y' u v U V} :
      Pick x x' X X' → Pick y y' Y Y' → valid x' y' → separated X' Y' →
      Extended d n x' y' X' Y' u v U V → Extended d (n+1) x y X Y u v U V

/-- Delete the steps on extra coordinates. Every remaining step is a
fresh, legal trade on the original instance. -/
theorem project {n x y X Y u v U V} (t : Extended d n x y X Y u v U V)
    (s : separated X Y) : ∃ m, Trail m x y u v := by
  induction t with
  | stop => exact ⟨0,Trail.stop _ _⟩
  | @next n x y x' y' X Y X' Y' u v U V l r hv after _ ih =>
    obtain ⟨m,tail⟩ := ih after
    rcases l with ⟨a,ha,fa,rfl,rfl⟩ | ⟨i,hi,rfl,ei⟩ <;>
      rcases r with ⟨b,hb,fb,rfl,rfl⟩ | ⟨j,hj,rfl,ej⟩
    · exact ⟨m+1,Trail.next ha hb fa fb hv tail⟩
    · exact False.elim (after.1 j ⟨fun h => s.2 j ⟨h,hj⟩,(ej j).mpr (.inr rfl)⟩)
    · exact False.elim (after.2 i ⟨(ei i).mpr (.inr rfl),fun h => s.1 i ⟨hi,h⟩⟩)
    · exact ⟨m,tail⟩

/-- With d extra coordinates, prescribe the original four labels and
all d added left labels. No choice of final right labels works. -/
theorem no_extended (d : Nat) (v : Mask) (V : Extra d) :
    ¬ Extended d (4+d) 0 0 (fun _ => False) (fun _ => False) 15 v (fun _ => True) V := by
  intro t
  obtain ⟨m,h⟩ := project t (by simp [separated])
  exact no_marked_trail m v h
end BasisExchange.P1
