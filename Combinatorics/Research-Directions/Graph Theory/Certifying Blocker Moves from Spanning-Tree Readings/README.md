# Certifying Blocker Moves from Spanning-Tree Readings

Saman Farhat

**Research Directions · RD-22**

**Primary subject**  
Combinatorics / Graph Theory

**Secondary subject**  
Information Theory / Information Leakage

[Manuscript PDF](Certifying%20Blocker%20Moves%20from%20Spanning-Tree%20Readings.pdf)

## Abstract

The active edges of a network form a hidden spanning tree. Before the tree changes, each blocker must leave its edge for an unused edge sharing an endpoint with it, and different blockers need different destinations. On five vertices, one observer reports that exactly one tree edge lies outside a reference tree. Another counts two leaves, vertices incident with a single tree edge. Each reading alone leaves every candidate destination active in some possible tree. Together they certify exactly one move and leave four trees possible. For any nonempty family of possible trees, a common move amounts to matching the blockers to reachable edges unused throughout the family. We give polynomial-time algorithms to find these edges for one reference-distance interval on connected graphs and for combined distance and degree constraints on cacti, graphs in which distinct cycles share no edges. If the tree may hold or make any one-edge exchange avoiding the occupied edges, only those occupied edges are certainly unused after an unobserved update. The blockers can then move again without new readings exactly when they can permute the occupied edges by legal moves.

## Lean Formalization

**No public formalization available**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Earlier manuscript attribution

The earlier version listed Amirhoshang Hoseinpour Dehkordi as coauthor. Saman Farhat is the sole author of this version by agreement.

## Citation

Saman Farhat. “Certifying Blocker Moves from Spanning-Tree Readings.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
