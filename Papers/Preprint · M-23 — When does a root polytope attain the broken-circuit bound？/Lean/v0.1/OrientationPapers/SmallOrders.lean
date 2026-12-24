import OrientationPapers.ConnectedSearch

namespace Papers.OrientationSearch

def allConnectedHaveGreatest (n : ℕ) (acyclicOnly : Bool) : Bool :=
  (connectedGraphs n).all fun es => greatestTest n (chosenProfiles n acyclicOnly es)

theorem allConnectedHaveGreatest_correct (n : ℕ) (acyclicOnly : Bool)
    (positive : ∀ es∈connectedGraphs n, ∀ p∈chosenProfiles n acyclicOnly es,
      ∀ i<n, 0≤p i)
    (degree : ∀ es∈connectedGraphs n, ∀ p∈chosenProfiles n acyclicOnly es,
      ∀ i≥n, p i=0) :
    allConnectedHaveGreatest n acyclicOnly=true ↔
      ∀ es∈connectedGraphs n, ∃ p∈chosenProfiles n acyclicOnly es,
        ∀ q∈chosenProfiles n acyclicOnly es, ∀ i, q i≤p i := by
  rw [allConnectedHaveGreatest,List.all_eq_true]
  constructor
  · intro h es he
    exact (greatestTest_correct _ _ (positive es he) (degree es he)).mp (h es he)
  · intro h es he
    exact (greatestTest_correct _ _ (positive es he) (degree es he)).mpr (h es he)

/-- The first two nontrivial orders use the literal finite labeled
search. These proof terms reduce the small closed Boolean inputs
inside the kernel when later elaborated. -/
theorem greatest_order_two (acyclicOnly : Bool) :
    allConnectedHaveGreatest 2 acyclicOnly=true := by
  cases acyclicOnly <;> decide

theorem greatest_order_three (acyclicOnly : Bool) :
    allConnectedHaveGreatest 3 acyclicOnly=true := by
  cases acyclicOnly <;> decide

end Papers.OrientationSearch
