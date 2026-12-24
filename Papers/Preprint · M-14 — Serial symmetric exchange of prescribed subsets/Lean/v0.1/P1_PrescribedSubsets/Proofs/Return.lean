import P1_PrescribedSubsets.Proofs.P1

/-! P1, §2.2. The fourth trade sends a previously used B label back. -/
namespace BasisExchange.P1
set_option maxHeartbeats 16000000

/-- After three fresh trades, send a previously received b back and take
a new c. Then make the last fresh exchange. The terminal right mask is 27,
corresponding to labels 1, 2, 4 and 5. -/
theorem one_return :
    ∃ (x y b c : Mask), Trail 3 0 0 x y ∧
      single b ∧ sub b y ∧ single c ∧ y &&& c = 0 ∧
      valid x ((y &&& (~~~b)) ||| c) ∧ Trail 1 x ((y &&& (~~~b)) ||| c) 15 27 := by
  refine ⟨7,73,64,2,?_,?_,?_,?_,?_,?_,?_⟩
  · refine Trail.next (a := 1) (b := 64) ?_ ?_ ?_ ?_ ?_ ?_
    · unfold single; decide
    · unfold single; decide
    · decide
    · decide
    · unfold valid independent sub; decide +kernel
    refine Trail.next (a := 2) (b := 1) ?_ ?_ ?_ ?_ ?_ ?_
    · unfold single; decide
    · unfold single; decide
    · decide
    · decide
    · unfold valid independent sub; decide +kernel
    refine Trail.next (a := 4) (b := 8) ?_ ?_ ?_ ?_ ?_ ?_
    · unfold single; decide
    · unfold single; decide
    · decide
    · decide
    · unfold valid independent sub; decide +kernel
    exact Trail.stop _ _
  · unfold single; decide
  · decide
  · unfold single; decide
  · decide
  · unfold valid independent sub; decide +kernel
  · refine Trail.next (a := 8) (b := 16) ?_ ?_ ?_ ?_ ?_ ?_
    · unfold single; decide
    · unfold single; decide
    · decide
    · decide
    · unfold valid independent sub; decide +kernel
    exact Trail.stop _ _
end BasisExchange.P1
