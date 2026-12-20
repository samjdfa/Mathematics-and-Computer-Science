# Serial verification after erasure with a random-walk archive

Saman Farhat

**Research Directions · RD-06**

**Primary subject**  
Computational Complexity / Proof Systems

**Secondary subject**  
Probability / Random Walks

[Manuscript PDF](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf)

## Abstract

How well can a prover answer a follow-up question after its first exchange has been erased? The prover may retain a bounded summary and reread its first question with an independent random-walk cursor starting at the last bit. When the follow-up requests one uniformly chosen bit from a string of independent fair bits, the optimal error after erasure with no summary is half the expected fraction of the archive left unseen. When the prover must pass every check in a batch, an untouched prefix can instead determine the outcome of the entire trial. We construct a classical verifier for every language in nondeterministic exponential time with perfect completeness. On false inputs, with sublinear retained bits in the number of independent checks and sufficient recovery resources, the optimal acceptance probability after erasure approaches the probability of reading the whole archive. For contiguous equal-width blocks this gives a Brownian exit law on the quadratic time scale. With memory proportional to the number of checks, a one-way coding threshold determines the distance the prover must travel. We identify exact rates for independent requests and for a class of requests whose addresses reveal the set of legal tuples.

## Lean Formalization

**No public formalization available**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Earlier manuscript attribution

The earlier version listed Farzad Didehvar as coauthor. Saman Farhat is the sole author of this version by agreement.

## Citation

Saman Farhat. “Serial verification after erasure with a random-walk archive.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
