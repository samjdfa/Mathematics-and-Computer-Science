# Minimizing the Largest Flip in Perfect Matching Reconfiguration

**M-16 · Author-assessed preprint** · Saman Farhat · 44 pages

[PDF](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf) · Version 1.0

**Fields** [Algorithms and Optimization](../../index.html?field=Algorithms%20and%20Optimization) · [Reconfiguration](../../index.html?field=Reconfiguration) · [Computational Complexity](../../index.html?field=Computational%20Complexity) · [Search Complexity](../../index.html?field=Search%20Complexity) · [Algorithms](../../index.html?field=Algorithms) · [Graph Theory](../../index.html?field=Graph%20Theory)

A flip on an alternating cycle replaces several edges of a perfect matching at once.

## Abstract

A flip on an alternating cycle replaces several edges of a perfect matching at once. We minimize the largest number of edges replaced in one flip along a route between two given perfect matchings. Unless P = PSPACE, no polynomial-time algorithm can estimate this minimum from above within a factor of n1−ε for any fixed 0 < ε < 1, even on n-vertex bipartite graphs of maximum degree five. For every fixed rational η > 0 we give a deterministic polynomial-time upper estimate with additive error at most ηn on all bipartite graphs with a perfect matching. The same guarantee holds for the least cap that connects all perfect matchings. We partition the vertices so that few matched edges cross between parts and all matchings with the same crossing edges communicate by small flips. We then use assignment duality to approximate the cost of joining two such classes. For either optimum, fix b = ⌈βn⌉ with rational 0 < β < 1/2. Distinguishing values at most b − g from values at least b takes polynomial time for every fixed positive linear gap and quasipolynomial time for g = ⌈n/ log2 n⌉. It is NP-complete for g = ⌈n1−ε ⌉ with fixed rational 0 < ε < 1, even on connected bipartite graphs of maximum degree five. Finally, allowing six-cycles alongside squares can reduce the shortest route from Θ(n3/2 ) to Θ(n) in this graph class.

## Downloads

[Manuscript PDF](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25466193) · [Hexagon](https://hexagonmath.org/abs/2612.05290v1) · [LaTeX source on Hexagon](https://hexagonmath.org/src/2612.05290v1)

## Lean Formalization

**v0.1 preliminary formalization snapshot**. Build not run, axiom audit pending, independent Lake reproduction no independent pass recorded. The scope guide lists the checked results and open parts. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Minimizing the Largest Flip in Perfect Matching Reconfiguration.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [Introduction](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=1)
- [A chain of square flips](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=4)
- [Certificates at large caps](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=8)
- [Encoding the optimum with a path](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=10)
- [An additive approximation scheme](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=16)
- [The number of flips under a cap](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=24)
- [Conclusion](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=26)
- [Local matching lists](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=26)
- [Recognizing a proposed square route](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=27)
- [Mixed-length gaps from the earlier edge gadget](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=27)
- [Further consequences of cycle splitting](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=28)
- [Cycle rank and distance from the maximum cap](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=29)
- [Time spent below perfect size](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=30)
- [Direct tests for two linear widths](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=31)
- [Finding a crossing by linear optimization](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=35)
- [How a nice-path gap transfers to flips](Minimizing%20the%20Largest%20Flip%20in%20Perfect%20Matching%20Reconfiguration.pdf#page=37)
