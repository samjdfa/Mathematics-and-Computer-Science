# Where to Break Paths to Minimize the Spectral Gap

Saman Farhat

**Papers · M-31**

**Primary subject**  
Algorithms and Optimization / Spectral Optimization

**Secondary subject**  
Combinatorics / Graph Theory

[Manuscript PDF](Where%20to%20Break%20Paths%20to%20Minimize%20the%20Spectral%20Gap.pdf)

## Abstract

Join pairs of vertices of a tree by new paths. On each path, keep the two end edges and remove one edge in between. Which choices give the slowest averaging on the resulting tree? For small averaging steps this means minimizing the second eigenvalue of the graph Laplacian. For each fixed ε > 0 we give a deterministic polynomial-time algorithm that finds a tree within a factor of 2 + ε of the minimum. Deciding whether the minimum is at most a given threshold is NP-complete even when each added path has four edges and every feasible tree has diameter six. The same holds at diameter eight with pairwise vertex-disjoint added paths of four edges. When the diameter may grow, there is no polynomial-time approximation scheme for finding a tree, even with these disjoint paths, unless P = NP. We also study averaging when each transfer is rounded to a fixed grid. Eventually all transfers stop. The edges used infinitely often give a sharp error bound for periodic schedules with a large enough input range. Changing the breaks can reduce the worst final root-mean-square error by a factor linear in the number of vertices, even at maximum degree five.

## Lean Formalization

**Formalization in progress**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Citation

Saman Farhat. “Where to Break Paths to Minimize the Spectral Gap.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
