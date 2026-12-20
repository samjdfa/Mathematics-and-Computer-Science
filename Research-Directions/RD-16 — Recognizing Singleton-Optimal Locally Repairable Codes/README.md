# Recognizing Singleton-Optimal Locally Repairable Codes

**RD-16 · Preliminary research** · Saman Farhat · 15 pages

[PDF](Recognizing%20Singleton-Optimal%20Locally%20Repairable%20Codes.pdf) · Version 1.0

**Fields** [Information Theory](../../index.html?field=Information%20Theory) · [Coding Theory](../../index.html?field=Coding%20Theory) · [Computational Complexity](../../index.html?field=Computational%20Complexity) · [Search Complexity](../../index.html?field=Search%20Complexity) · [Algorithms](../../index.html?field=Algorithms)

A linear code can have short equations that repair every symbol even when none are apparent in its matrix.

## Abstract

A linear code can have short equations that repair every symbol even when none are apparent in its matrix. Given a generator or parity-check matrix and a positive integer r, we decide whether each symbol can be recovered from at most r others and the code attains the corresponding Singleton-type distance bound. Recognition takes deterministic polynomial time over every fixed finite field. When the target distance is two, the algorithm works over varying fields and, on acceptance, returns a basis of repair equations in O(n6 ) field operations and comparisons for a code of length n. Column multiplicities identify all but at most three directions of a basis whose inverse recovers the repair equations. For binary codes, linear dependencies split the search into independent parts. In each part the overlap among repairs bounds the rank. The multiplicity argument also applies to integer-weighted columns. Over varying fields with unrestricted target distance, recognition is coNP-complete already when the repair radius equals the dimension.

## Downloads

[Manuscript PDF](Recognizing%20Singleton-Optimal%20Locally%20Repairable%20Codes.pdf)

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Recognizing Singleton-Optimal Locally Repairable Codes.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [The recognition problem](Recognizing%20Singleton-Optimal%20Locally%20Repairable%20Codes.pdf#page=1)
- [Repair checks and a criterion at distance two](Recognizing%20Singleton-Optimal%20Locally%20Repairable%20Codes.pdf#page=2)
- [Recovering the basis from column multiplicities](Recognizing%20Singleton-Optimal%20Locally%20Repairable%20Codes.pdf#page=3)
- [Decomposing the binary repair search](Recognizing%20Singleton-Optimal%20Locally%20Repairable%20Codes.pdf#page=5)
- [Recognition at larger target distance](Recognizing%20Singleton-Optimal%20Locally%20Repairable%20Codes.pdf#page=8)
- [Weighted short bases at arbitrary slack](Recognizing%20Singleton-Optimal%20Locally%20Repairable%20Codes.pdf#page=11)
- [Consequences and open questions](Recognizing%20Singleton-Optimal%20Locally%20Repairable%20Codes.pdf#page=13)
- [Binary affine slices and the length constraint](Recognizing%20Singleton-Optimal%20Locally%20Repairable%20Codes.pdf#page=14)
