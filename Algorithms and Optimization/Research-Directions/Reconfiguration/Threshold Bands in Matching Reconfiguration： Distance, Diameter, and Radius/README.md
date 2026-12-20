# Threshold Bands in Matching Reconfiguration: Distance, Diameter, and Radius

Saman Farhat

**Research Directions · RD-09**

**Primary subject**  
Algorithms and Optimization / Reconfiguration

**Secondary subject**  
Computational Complexity / Search Complexity

[Manuscript PDF](Threshold%20Bands%20in%20Matching%20Reconfiguration%EF%BC%9A%20Distance%2C%20Diameter%2C%20and%20Radius.pdf)

## Abstract

A flip replaces one edge of a matching by another. How hard is it to decide whether the minimum number of flips between two matchings lies in a given interval? More generally, we supply a list of upper bounds and ask whether an odd number of them hold for a single metric value. For every fixed list length j ≥ 1, with bounds written in unary, this problem is complete for the jth Boolean level over NP for flip distance, over Πp2 for diameter, and over Σp3 for radius. Distance hardness holds on connected bipartite graphs with one unmatched vertex. For diameter and radius, a move replaces one edge of a maximum matching, and the hard graphs have one unmatched vertex per component. The proofs combine instances whose metric values add. A modification of the diameter reduction makes every false formula cost exactly one extra flip. Consequently, testing exact diameter is complete for the second Boolean level over Πp2 , and testing odd diameter or an input-length list of diameter bounds is complete for polynomial time with parallel Σp2 queries. The fixed-length radius result needs only control of false formulas. We give the stronger exact-value and parallel-query radius classifications assuming that every candidate centre has a target at least as far away as a specified threshold.

## Lean Formalization

**No public formalization available**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Citation

Saman Farhat. “Threshold Bands in Matching Reconfiguration: Distance, Diameter, and Radius.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
