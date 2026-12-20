# Barrier Width and Token Exchanges in Independent Set Reconfiguration

Saman Farhat

**Research Directions · RD-13**

**Primary subject**  
Algorithms and Optimization / Reconfiguration

**Secondary subject**  
Computational Complexity / Search Complexity

[Manuscript PDF](Barrier%20Width%20and%20Token%20Exchanges%20in%20Independent%20Set%20Reconfiguration.pdf)

## Abstract

Two independent sets of the same size may be connected only by passing through smaller sets. Suppose each move adds or removes one vertex. The barrier width is the smallest achievable bound on the number of consecutive positions below the endpoint size. We prove that width at most 2r − 1 is equivalent to reachability by exchanges of at most r vertices at a time, for every positive integer r. Define the depth as the least possible maximum deficit. At depth at least two, the width is twice the minimum feasible exchange size minus one. On n vertices, the widths at depth d ≥ 2 are exactly the odd integers from 2d − 1 to n − 1. At depths zero and one, width equals depth. Even when the depth is known to be exactly two, distinguishing width three from width at least five is PSPACE-complete on line graphs. At this depth, width three occurs exactly when subsets of the two endpoints can be joined by single exchanges one vertex below full size, with every set on the route extendable to the endpoint size.

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Citation

Saman Farhat. “Barrier Width and Token Exchanges in Independent Set Reconfiguration.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
