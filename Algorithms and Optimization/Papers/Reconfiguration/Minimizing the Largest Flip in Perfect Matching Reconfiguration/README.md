# Minimizing the Largest Flip in Perfect Matching Reconfiguration

Saman Farhat

**Papers · M-16**

**Primary subject**  
Algorithms and Optimization / Reconfiguration

**Secondary subject**  
Computational Complexity / Search Complexity

[Manuscript PDF](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf)

## Abstract

A flip on an alternating cycle replaces several edges of a perfect matching at once. We minimize the largest number of edges replaced in one flip along a route between two given perfect matchings. Unless P = PSPACE, no polynomial-time algorithm can estimate this minimum from above within a factor of n1−ε for any fixed 0 < ε < 1, even on n-vertex bipartite graphs of maximum degree five. For every fixed rational η > 0 we give a deterministic polynomial-time upper estimate with additive error at most ηn on all bipartite graphs with a perfect matching. The same guarantee holds for the least cap that connects all perfect matchings. We partition the vertices so that few matched edges cross between parts and all matchings with the same crossing edges communicate by small flips. We then use assignment duality to approximate the cost of joining two such classes. For either optimum, fix b = ⌈βn⌉ with rational 0 < β < 1/2. Distinguishing values at most b − g from values at least b takes polynomial time for every fixed positive linear gap and quasipolynomial time for g = ⌈n/ log2 n⌉. It is NP-complete for g = ⌈n1−ε ⌉ with fixed rational 0 < ε < 1, even on connected bipartite graphs of maximum degree five. Finally, allowing six-cycles alongside squares can reduce the shortest route from Θ(n3/2 ) to Θ(n) in this graph class.

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Citation

Saman Farhat. “Minimizing the Largest Flip in Perfect Matching Reconfiguration.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
