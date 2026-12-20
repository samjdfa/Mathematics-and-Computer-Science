# Memory and First-Passage Deadlines in Serial Verification

**RD-07 · Preliminary research** · Saman Farhat · 17 pages

[PDF](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf) · Version 1.0

**Fields** [Computational Complexity](../../index.html?field=Computational%20Complexity) · [Proof Systems](../../index.html?field=Proof%20Systems) · [Probability](../../index.html?field=Probability) · [First-Passage Processes](../../index.html?field=First-Passage%20Processes) · [Random Walks](../../index.html?field=Random%20Walks)

A prover answers two correlated questions in sequence.

## Abstract

A prover answers two correlated questions in sequence. Between replies its memory may be erased, but it can keep a short message and recover old questions by following an independent random walk along an archive. How soon can it pass every check in a batch of independent tests? For a fixed finite test that permits certain success with full memory, we identify the critical number of retained bits per test for success without archive access after erasure. The rate is the minimum conditional mutual information between the first question and a table of second answers consistent with one first reply, given the second question. Below this rate, success after erasure decays exponentially when the archive is unavailable. Retaining a fraction 0 ≤ f < 1 of a positive critical rate multiplies the asymptotic deadline by (1 − f )2 at each acceptance level strictly between the nonerasure probability and one. The limiting acceptance curve is a Brownian first-exit distribution rescaled by this factor. The same law at zero retained rate holds even for growing hypergraph coloring tests if every coloring leaves a uniformly positive fraction of edges monochromatic. For the test on all ten triples of five vertices, the threshold for success tending to one is about 0.07247 bits per test. Certainty on every supported input has the larger asymptotic rate of 0.07400 bits per test (rounded).

## Downloads

[Manuscript PDF](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf)

## Lean Formalization

**No public formalization available**. The paper and its Lean companion are versioned independently. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Memory and First-Passage Deadlines in Serial Verification.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [Introduction](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf#page=1)
- [The test, the archive and the deadline](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf#page=3)
- [Reducing recovery to the unread tests](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf#page=4)
- [Sublinear memory when the hypergraph varies](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf#page=6)
- [The one-way threshold for a fixed test](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf#page=8)
- [The fixed-test recovery deadline](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf#page=10)
- [Two memory rates on five vertices](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf#page=11)
- [What determines the deadline?](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf#page=13)
- [Hitting times at a held boundary](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf#page=14)
- [A finite code for the five-vertex test](Memory%20and%20First-Passage%20Deadlines%20in%20Serial%20Verification.pdf#page=15)

## Earlier manuscript attribution

The earlier version listed Farzad Didehvar as coauthor. Saman Farhat is the sole author of this version by agreement.
