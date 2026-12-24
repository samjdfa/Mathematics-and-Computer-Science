# Where to Break Paths to Minimize the Spectral Gap

**M-31 · Author-assessed preprint** · Saman Farhat · 20 pages

[PDF](Where%20to%20Break%20Paths%20to%20Minimize%20the%20Spectral%20Gap.pdf) · Version 1.0

**Fields** [Algorithms and Optimization](../../index.html?field=Algorithms%20and%20Optimization) · [Spectral Optimization](../../index.html?field=Spectral%20Optimization) · [Combinatorics](../../index.html?field=Combinatorics) · [Graph Theory](../../index.html?field=Graph%20Theory) · [Algorithms](../../index.html?field=Algorithms)

Join pairs of vertices of a tree by new paths.

## Abstract

Join pairs of vertices of a tree by new paths. On each path, keep the two end edges and remove one edge in between. Which choices give the slowest averaging on the resulting tree? For small averaging steps this means minimizing the second eigenvalue of the graph Laplacian. For each fixed ε > 0 we give a deterministic polynomial-time algorithm that finds a tree within a factor of 2 + ε of the minimum. Deciding whether the minimum is at most a given threshold is NP-complete even when each added path has four edges and every feasible tree has diameter six. The same holds at diameter eight with pairwise vertex-disjoint added paths of four edges. When the diameter may grow, there is no polynomial-time approximation scheme for finding a tree, even with these disjoint paths, unless P = NP. We also study averaging when each transfer is rounded to a fixed grid. Eventually all transfers stop. The edges used infinitely often give a sharp error bound for periodic schedules with a large enough input range. Changing the breaks can reduce the worst final root-mean-square error by a factor linear in the number of vertices, even at maximum degree five.

## Downloads

[Manuscript PDF](Where%20to%20Break%20Paths%20to%20Minimize%20the%20Spectral%20Gap.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25466309) · [Hexagon](https://hexagonmath.org/abs/2612.05199v1) · [LaTeX source on Hexagon](https://hexagonmath.org/src/2612.05199v1)

## Lean Formalization

**v0.1 preliminary formalization snapshot**. Build passed, axiom audit passed, independent Lake reproduction setup failed or timed out. The scope guide lists the checked results and open parts. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Where to Break Paths to Minimize the Spectral Gap.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [Where should a path be broken?](Where%20to%20Break%20Paths%20to%20Minimize%20the%20Spectral%20Gap.pdf#page=1)
- [A bound from one weighted core](Where%20to%20Break%20Paths%20to%20Minimize%20the%20Spectral%20Gap.pdf#page=3)
- [Finding a tree within a factor of two plus epsilon](Where%20to%20Break%20Paths%20to%20Minimize%20the%20Spectral%20Gap.pdf#page=5)
- [Hardness of the minimum gap problem](Where%20to%20Break%20Paths%20to%20Minimize%20the%20Spectral%20Gap.pdf#page=7)
- [Averaging with rounded transfers](Where%20to%20Break%20Paths%20to%20Minimize%20the%20Spectral%20Gap.pdf#page=13)
- [Which errors can remain?](Where%20to%20Break%20Paths%20to%20Minimize%20the%20Spectral%20Gap.pdf#page=15)
- [Realizing the switches with moving blockers](Where%20to%20Break%20Paths%20to%20Minimize%20the%20Spectral%20Gap.pdf#page=18)
