# Recognizing Singleton-Optimal Locally Repairable Codes

Saman Farhat

**Research Directions · RD-16**

**Primary subject**  
Information Theory / Coding Theory

**Secondary subject**  
Computational Complexity / Search Complexity

[Manuscript PDF](Recognizing%20Singleton-Optimal%20Locally%20Repairable%20Codes.pdf)

## Abstract

A linear code can have short equations that repair every symbol even when none are apparent in its matrix. Given a generator or parity-check matrix and a positive integer r, we decide whether each symbol can be recovered from at most r others and the code attains the corresponding Singleton-type distance bound. Recognition takes deterministic polynomial time over every fixed finite field. When the target distance is two, the algorithm works over varying fields and, on acceptance, returns a basis of repair equations in O(n6 ) field operations and comparisons for a code of length n. Column multiplicities identify all but at most three directions of a basis whose inverse recovers the repair equations. For binary codes, linear dependencies split the search into independent parts. In each part the overlap among repairs bounds the rank. The multiplicity argument also applies to integer-weighted columns. Over varying fields with unrestricted target distance, recognition is coNP-complete already when the repair radius equals the dimension.

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Citation

Saman Farhat. “Recognizing Singleton-Optimal Locally Repairable Codes.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
