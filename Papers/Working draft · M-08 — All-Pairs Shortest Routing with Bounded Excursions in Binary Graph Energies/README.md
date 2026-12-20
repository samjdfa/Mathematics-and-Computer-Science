# All-Pairs Shortest Routing with Bounded Excursions in Binary Graph Energies

**M-08 · In preparation** · Saman Farhat · 28 pages

[PDF](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf) · Version 1.0

**Fields** [Algorithms and Optimization](../../index.html?field=Algorithms%20and%20Optimization) · [Reconfiguration](../../index.html?field=Reconfiguration) · [Combinatorics](../../index.html?field=Combinatorics) · [Graph Theory](../../index.html?field=Graph%20Theory) · [Algorithms](../../index.html?field=Algorithms)

A binary configuration on a graph pays one unit for each bit that differs from a preferred word and a common nonnegative rational weight for each edge whose ends disagree.

## Abstract

A binary configuration on a graph pays one unit for each bit that differs from a preferred word and a common nonnegative rational weight for each edge whose ends disagree. Can every pair of configurations at or below a cutoff be joined by flipping each differing bit once, with a bound on consecutive visits above the cutoff? Recognition is coNP-complete even for connected graphs with preferred word zero, unit edge weight and run bound one. On the family used to prove hardness, one algorithm finds a shortest route to zero from every configuration at or below the cutoff, in polynomial time and without crossing the cutoff. For a run bound given in binary, a failure certificate can be checked with at most n minimum cuts on an n-vertex graph. When the run bound holds for all pairs, these cuts also construct a qualifying route in polynomial time. A height bound limits the maximum excess above the cutoff. Separate run and height guarantees for all pairs imply a joint guarantee, although the two bounds can require different routes for one pair. For n ≥ 1, with edge weight n + 1 and cutoff n, a height allowance (n + 1)k is feasible for all pairs exactly when the graph has cutwidth at most k, for every integer k ≥ 0. This gives an NP-complete height problem. General height-only and joint recognition are NP-hard and coNP-hard and belong to Πp2 .

## Downloads

[Manuscript PDF](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf)

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “All-Pairs Shortest Routing with Bounded Excursions in Binary Graph Energies.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [The all-pairs routing problem](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf#page=1)
- [Short blocks and failure certificates](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf#page=4)
- [Variable run bounds and coordinate intervals](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf#page=6)
- [Height caps, layouts and an NP-complete slice](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf#page=11)
- [Failure at a supplied starting state](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf#page=15)
- [Reciprocal weights and exact excursions](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf#page=17)
- [Connected graphs with run bound one](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf#page=21)
- [Related work](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf#page=23)
- [Conclusion and open questions](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf#page=25)
- [Complete enumeration for the five-vertex example](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf#page=26)
- [Index of notation](All-Pairs%20Shortest%20Routing%20with%20Bounded%20Excursions%20in%20Binary%20Graph%20Energies.pdf#page=26)
