# First- and Third-Solution Degrees for Leaf and Pigeonhole Circuits

Saman Farhat

**Research Directions · RD-02**

**Primary subject**  
Computational Complexity / Search Complexity

**Secondary subject**  
Logic and Computability / Computability Theory

[Manuscript PDF](First-%20and%20Third-Solution%20Degrees%20for%20Leaf%20and%20Pigeonhole%20Circuits.pdf)

## Abstract

How hard is it to find a third solution once two distinct solutions are known? We compare this task with finding a first solution in a family of instances generated in polynomial time. Each instance is either a circuit describing a graph of maximum degree two with a marked leaf, or a circuit mapping n bits to n bits. In the graph, every other leaf is a solution. In the square circuit, every input mapped to zero and every unordered pair of colliding inputs is a solution. We classify the ordered pairs of degrees under polynomial-time search reductions. For leaf families, both degrees range independently over PPA, the class based on finding an unmarked leaf. For square families with no instance having exactly two certificates, the first degree ranges over PPP, the pigeonhole class, and the third ranges independently over all of TFNP, the class of total NP search problems. The difference arises because two supplied leaves can be removed while preserving the parity guarantee. In a square circuit, two explicit certificates can instead be supplied in advance, leaving exactly one collision for each witness accepted by a chosen verifier.

## Lean Formalization

**No public formalization available**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Citation

Saman Farhat. “First- and Third-Solution Degrees for Leaf and Pigeonhole Circuits.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
