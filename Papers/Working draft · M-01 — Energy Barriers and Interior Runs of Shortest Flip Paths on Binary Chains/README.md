# Energy Barriers and Interior Runs of Shortest Flip Paths on Binary Chains

**M-01 · In preparation** · Saman Farhat · 51 pages

[PDF](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf) · Version 1.0

**Fields** [Algorithms and Optimization](../../index.html?field=Algorithms%20and%20Optimization) · [Reconfiguration](../../index.html?field=Reconfiguration) · [Discrete Optimization](../../index.html?field=Discrete%20Optimization)

Changing a binary word into another takes the fewest flips when each differing bit changes once.

## Abstract

Changing a binary word into another takes the fewest flips when each differing bit changes once. Which order keeps the energy low along the way? Each bit pays one unit for differing from its preferred value, and neighboring bits pay a wall price when they disagree. For a common wall price 𝜆 ∈ [0, 1], the sharp worst-case rise above the higher endpoint energy is max(0, 2𝜆 − 1). A shortest path attaining this guarantee returns to the endpoint level or below on the next flip whenever it exceeds that level. For unequal prices in [0, 1], we compute the least universal allowance in polynomial time when at most a prescribed number of flips may separate energy checks. One interval witnesses the worst case. Flipping the entire interval does not raise the energy, although flipping any nonempty proper subset does. On eight sites with at most two flips between checks, working from the ends costs an extra 0.07 units. Starting in the middle costs 0.03. On intervals of this kind, with at most two flips between checks and prices in (1/2, 1], we construct examples that prescribe, within explicit bounds, the saving from each additional stretch of flipped sites that touches neither end of the interval. The greatest number of these interior runs needed at minimum allowance is bounded for any fixed number of prices, and we determine it exactly when all prices in an interval are available.

## Downloads

[Manuscript PDF](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf)

## Lean Formalization

**Formalization in progress**. The paper and its Lean companion are versioned independently. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Energy Barriers and Interior Runs of Shortest Flip Paths on Binary Chains.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [Introduction](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=1)
- [1 A sharp energy bound at a common wall price](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=2)
- [2 How much allowance does a row of unequal prices need?](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=5)
- [3 An eight-site route that must start in the middle](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=7)
- [4 Prescribing the price of each extra run](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=9)
- [5 What limits the number of interior runs?](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=13)
- [A Detours, execution and circular chains](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=15)
- [B The exact allowance for an ordered row of prices](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=18)
- [C How many price levels pay for a run?](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=25)
- [D Reordering a path while preserving an energy limit](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=28)
- [E Prices drawn from intervals](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=31)
- [F Changing the number of flips between checkpoints](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=33)
- [G Other wall prices and other site costs](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=36)
- [H Other constructions and finite certificates](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=39)
- [I Proofs for restricted price sets](Energy%20Barriers%20and%20Interior%20Runs%20of%20Shortest%20Flip%20Paths%20on%20Binary%20Chains.pdf#page=44)
