# Serial verification after erasure with a random-walk archive

**RD-06 · Preliminary research** · Saman Farhat · 19 pages

[PDF](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf) · Version 1.0

**Fields** [Computational Complexity](../../index.html?field=Computational%20Complexity) · [Proof Systems](../../index.html?field=Proof%20Systems) · [Probability](../../index.html?field=Probability) · [Random Walks](../../index.html?field=Random%20Walks)

How well can a prover answer a follow-up question after its first exchange has been erased?

## Abstract

How well can a prover answer a follow-up question after its first exchange has been erased? The prover may retain a bounded summary and reread its first question with an independent random-walk cursor starting at the last bit. When the follow-up requests one uniformly chosen bit from a string of independent fair bits, the optimal error after erasure with no summary is half the expected fraction of the archive left unseen. When the prover must pass every check in a batch, an untouched prefix can instead determine the outcome of the entire trial. We construct a classical verifier for every language in nondeterministic exponential time with perfect completeness. On false inputs, with sublinear retained bits in the number of independent checks and sufficient recovery resources, the optimal acceptance probability after erasure approaches the probability of reading the whole archive. For contiguous equal-width blocks this gives a Brownian exit law on the quadratic time scale. With memory proportional to the number of checks, a one-way coding threshold determines the distance the prover must travel. We identify exact rates for independent requests and for a class of requests whose addresses reveal the set of legal tuples.

## Downloads

[Manuscript PDF](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf)

## Lean Formalization

**No public formalization available**. The paper and its Lean companion are versioned independently. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Serial verification after erasure with a random-walk archive.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [Introduction](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=1)
- [A serial trial with erasure and rereading](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=2)
- [Recovering one uniformly requested bit](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=3)
- [Passing every check in an untouched prefix](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=5)
- [The false-acceptance curve](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=6)
- [From a memory rate to a travel distance](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=9)
- [A commitment tested at one random position](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=10)
- [When an address reveals the legal set](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=12)
- [The critical window in the binary check](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=14)
- [An achievable rate for the language verifier](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=15)
- [Conclusion](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=17)
- [Verification with only the branch record](Serial%20verification%20after%20erasure%20with%20a%20random-walk%20archive.pdf#page=17)

## Earlier manuscript attribution

The earlier version listed Farzad Didehvar as coauthor. Saman Farhat is the sole author of this version by agreement.
