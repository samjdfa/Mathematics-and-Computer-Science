# Choosing Diverse Minimum Vertex Covers under a Reconfiguration Budget

Saman Farhat

**Research Directions · RD-15**

**Primary subject**  
Algorithms and Optimization / Reconfiguration

**Secondary subject**  
Algorithms and Optimization / Discrete Optimization

[Manuscript PDF](Choosing%20Diverse%20Minimum%20Vertex%20Covers%20under%20a%20Reconfiguration%20Budget.pdf)

## Abstract

How far apart can minimum vertex covers be if we require a prescribed number of pairs to be reachable from one another, or to remain separated? A move adds or removes one vertex while keeping every edge covered. Two minimum covers are reachable at allowance b if some walk uses at most b spare vertices. When the minimum cover size equals the maximum matching size µ, one decomposition determines the least sufficient allowance for every pair. It is the largest cost of switching a block on which the covers differ. For each fixed integer b ≥ 0, at most ⌊µ/(b + 1)⌋ membership bits per cover determine reachability by equality. This bound is sharp. On bipartite graphs the labels give polynomial-time algorithms for selecting a farthest reachable or separated pair. For several endpoints, independent choices whose local regions have equal sizes within each coordinate admit a portfolio maximizing both total weighted disagreement and the number of separated pairs. For every fixed portfolio size k ≥ 2, allowance b ≥ 1 and requested pair type, there are recognizable graph classes where maximum diversity and the quota can each be attained in polynomial time. Deciding whether the same portfolio can meet a prescribed positive quota and retain the unrestricted maximum is NP-complete for both total and minimum pairwise distance.

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Earlier manuscript attribution

The earlier version listed Saad Mneimneh as coauthor. Saman Farhat is the sole author of this version by agreement.

## Citation

Saman Farhat. “Choosing Diverse Minimum Vertex Covers under a Reconfiguration Budget.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
