# Peak Loss and Temporary Capacity Along Sparse Regression Paths

**RD-21 · Preliminary research** · Saman Farhat · 32 pages

[PDF](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf) · Version 1.0

**Fields** [Algorithms and Optimization](../../index.html?field=Algorithms%20and%20Optimization) · [Sparse Optimization](../../index.html?field=Sparse%20Optimization) · [Reconfiguration](../../index.html?field=Reconfiguration)

Replacing one sparse linear predictor by another can require deploying a less accurate predictor while a coefficient slot is empty.

## Abstract

Replacing one sparse linear predictor by another can require deploying a less accurate predictor while a coefficient slot is empty. We minimize the largest population squared loss along a path that changes one coefficient at a time and never exceeds a given number of nonzeros. For any positive-definite covariance, this peak equals the cost of a path through fitted supports: adjacent fits can be joined by finitely many coefficient edits at the larger endpoint loss. When the covariance is I − U U ⊤ for a supplied factor U , rows of U that are proportional after adjoining their target coefficients can share a count in an exact search. With arbitrary rows and prescribed endpoints, grouping nearby directions gives a path within a factor 1 + α of the minimum peak at the original capacity. The running time is polynomial for fixed factor width, positive lower bound on the covariance eigenvalues, and relative tolerance 0 < α ≤ 1. It also bounds the least capacity needed at a given loss ceiling. For a rank-one downdate, suppose the initial predictor minimizes loss on a proxy block and the target equals a multiple of the downdate direction restricted to a disjoint block of equal size. Assume the direction is supported on the union of the two blocks. Sorting squared direction entries gives the exact peak to any prescribed nonnegative accuracy below the starting loss. If an edit can also delete and refit freely while inserting one coordinate, the sorted path minimizes both the number of above-ceiling deployments and their longest consecutive run. Two instances with the same spectrum and starting loss require 52 and 86 slots, respectively, under one-coefficient edits at the same ceiling and accuracy.

## Downloads

[Manuscript PDF](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf)

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Peak Loss and Temporary Capacity Along Sparse Regression Paths.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [Introduction](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=1)
- [From coefficient updates to a graph of supports](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=3)
- [An exact search when coordinates share directions](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=5)
- [A relative peak guarantee for arbitrary factor rows](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=7)
- [How many slots keep a replacement below a loss ceiling?](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=9)
- [When alignment determines the entire path](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=10)
- [One-coefficient updates and the vacancy value](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=14)
- [Mass concentration, capacity, and perturbations](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=16)
- [A restricted learning-and-installation consequence](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=20)
- [Limits of alignment](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=22)
- [Relation to earlier path and endpoint guarantees](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=24)
- [Conclusion](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=26)
- [Precision and bounded sampling](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=26)
- [Exact finite certificates](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=27)
- [Reproducing the finite calculations](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=30)
- [Index of notation](Peak%20Loss%20and%20Temporary%20Capacity%20Along%20Sparse%20Regression%20Paths.pdf#page=30)
