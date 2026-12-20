# Lossy Compression Before Random Suffix Recovery

**M-12 · In preparation** · Saman Farhat · 16 pages

[PDF](Lossy%20Compression%20Before%20Random%20Suffix%20Recovery.pdf) · Version 1.0

**Fields** [Information Theory](../../index.html?field=Information%20Theory) · [Source Coding](../../index.html?field=Source%20Coding) · [Entropy](../../index.html?field=Entropy) · [Random Walks](../../index.html?field=Random%20Walks)

How should an archive be compressed before a random final segment is recovered?

## Abstract

How should an archive be compressed before a random final segment is recovered? We study N independent fair bits and the error in answering a uniformly chosen bit query. The recovery length is independent of the data, and its distribution is known before storage. Although the decoder can use recovered bits to interpret the summary, p replacing the suffix of one approximate reconstruction by exact values comes within O( log log N/N ) of the minimum error, uniformly over recovery laws and storage budgets. Each position in that reconstruction is weighted by its probability of remaining missing. Suppose the storage rate (stored bits per source bit) converges and the missing fraction converges in distribution. Under the same maximum budget, advance knowledge of the recovery length strictly reduces limiting error exactly when the limiting rate is positive, the limiting missing fraction exceeds that rate with positive probability, and that fraction varies among incomplete recoveries. If every incomplete recovery leaves the same prefix missing, advance knowledge gives no gain at any finite length. For a random walk that reads the archive from its last bit, we compute the limiting error curve from the probability that Brownian motion stays inside an interval.

## Downloads

[Manuscript PDF](Lossy%20Compression%20Before%20Random%20Suffix%20Recovery.pdf)

- [Regenerate the numerical curve](Supplementary/regenerate_curve.py)

- [Numerical results](Supplementary/results.json)

- [Numerical checks](Supplementary/check_results.py)

- [Numerical implementation](Supplementary/numerics.py)

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Lossy Compression Before Random Suffix Recovery.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [Introduction](Lossy%20Compression%20Before%20Random%20Suffix%20Recovery.pdf#page=1)
- [Model and methods](Lossy%20Compression%20Before%20Random%20Suffix%20Recovery.pdf#page=2)
- [One reconstruction at finite length](Lossy%20Compression%20Before%20Random%20Suffix%20Recovery.pdf#page=4)
- [A limit for growing archives](Lossy%20Compression%20Before%20Random%20Suffix%20Recovery.pdf#page=7)
- [When does advance knowledge help?](Lossy%20Compression%20Before%20Random%20Suffix%20Recovery.pdf#page=9)
- [An archive explored by a random walk](Lossy%20Compression%20Before%20Random%20Suffix%20Recovery.pdf#page=11)
- [Conclusions](Lossy%20Compression%20Before%20Random%20Suffix%20Recovery.pdf#page=14)
- [The finite walk and its Brownian limit](Lossy%20Compression%20Before%20Random%20Suffix%20Recovery.pdf#page=14)

## Earlier manuscript attribution

The earlier version listed Farzad Didehvar as coauthor. Saman Farhat is the sole author of this version by agreement.

The manuscript’s contribution statement records the roles of both original contributors.
