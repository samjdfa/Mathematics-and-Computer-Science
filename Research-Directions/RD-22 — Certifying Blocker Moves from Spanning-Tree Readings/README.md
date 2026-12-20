# Certifying Blocker Moves from Spanning-Tree Readings

**RD-22 · Preliminary research** · Saman Farhat · 15 pages

[PDF](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf) · Version 1.0

**Fields** [Combinatorics](../../index.html?field=Combinatorics) · [Graph Theory](../../index.html?field=Graph%20Theory) · [Information Theory](../../index.html?field=Information%20Theory) · [Information Leakage](../../index.html?field=Information%20Leakage) · [Algorithms](../../index.html?field=Algorithms)

The active edges of a network form a hidden spanning tree.

## Abstract

The active edges of a network form a hidden spanning tree. Before the tree changes, each blocker must leave its edge for an unused edge sharing an endpoint with it, and different blockers need different destinations. On five vertices, one observer reports that exactly one tree edge lies outside a reference tree. Another counts two leaves, vertices incident with a single tree edge. Each reading alone leaves every candidate destination active in some possible tree. Together they certify exactly one move and leave four trees possible. For any nonempty family of possible trees, a common move amounts to matching the blockers to reachable edges unused throughout the family. We give polynomial-time algorithms to find these edges for one reference-distance interval on connected graphs and for combined distance and degree constraints on cacti, graphs in which distinct cycles share no edges. If the tree may hold or make any one-edge exchange avoiding the occupied edges, only those occupied edges are certainly unused after an unobserved update. The blockers can then move again without new readings exactly when they can permute the occupied edges by legal moves.

## Downloads

[Manuscript PDF](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf)

## Lean Formalization

**No public formalization available**. The paper and its Lean companion are versioned independently. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Certifying Blocker Moves from Spanning-Tree Readings.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [Introduction](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf#page=1)
- [The graph and one round](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf#page=2)
- [One move from two readings](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf#page=3)
- [Certifying a common move](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf#page=4)
- [Computing compatible edge occurrences](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf#page=6)
- [Reports over time](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf#page=8)
- [Finite-horizon guarding](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf#page=11)
- [Relation to existing work](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf#page=12)
- [Conclusion](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf#page=13)
- [Notation](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf#page=14)

## Earlier manuscript attribution

The earlier version listed Amirhoshang Hoseinpour Dehkordi as coauthor. Saman Farhat is the sole author of this version by agreement.
