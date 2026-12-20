# Lossy Compression Before Random Suffix Recovery

Saman Farhat

**Papers · M-12**

**Primary subject**  
Information Theory / Source Coding

**Secondary subject**  
Information Theory / Entropy

[Manuscript PDF](Lossy%20Compression%20Before%20Random%20Suffix%20Recovery.pdf)

## Abstract

How should an archive be compressed before a random final segment is recovered? We study N independent fair bits and the error in answering a uniformly chosen bit query. The recovery length is independent of the data, and its distribution is known before storage. Although the decoder can use recovered bits to interpret the summary, p replacing the suffix of one approximate reconstruction by exact values comes within O( log log N/N ) of the minimum error, uniformly over recovery laws and storage budgets. Each position in that reconstruction is weighted by its probability of remaining missing. Suppose the storage rate (stored bits per source bit) converges and the missing fraction converges in distribution. Under the same maximum budget, advance knowledge of the recovery length strictly reduces limiting error exactly when the limiting rate is positive, the limiting missing fraction exceeds that rate with positive probability, and that fraction varies among incomplete recoveries. If every incomplete recovery leaves the same prefix missing, advance knowledge gives no gain at any finite length. For a random walk that reads the archive from its last bit, we compute the limiting error curve from the probability that Brownian motion stays inside an interval.

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Earlier manuscript attribution

The earlier version listed Farzad Didehvar as coauthor. Saman Farhat is the sole author of this version by agreement.

The manuscript’s contribution statement records the roles of both original contributors.

[Regenerate the numerical curve](Supplementary/regenerate_curve.py)

[Numerical results](Supplementary/results.json)

[Numerical checks](Supplementary/check_results.py)

[Numerical implementation](Supplementary/numerics.py)

## Citation

Saman Farhat. “Lossy Compression Before Random Suffix Recovery.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
