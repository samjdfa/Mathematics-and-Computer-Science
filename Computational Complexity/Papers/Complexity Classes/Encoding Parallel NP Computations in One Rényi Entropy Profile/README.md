# Encoding Parallel NP Computations in One Rényi Entropy Profile

Saman Farhat

**Papers · M-22**

**Primary subject**  
Computational Complexity / Complexity Classes

**Secondary subject**  
Information Theory / Entropy

[Manuscript PDF](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf)

## Abstract

A circuit’s output distribution has a sequence of Rényi entropies. Give each order a pair of thresholds and promise that its entropy is either high or low, with the high orders forming an initial segment. How hard is it to decide whether that segment has odd length? We show that its parity can encode any polynomial-time decision based on a parallel batch of satisfiability queries. The circuit need only generate a uniform random archive and, on a rare independent √ event, replace it with the zero word. At the square output lengths n of the construction, all n threshold pairs are public and half a bit wide. Deciding parity from samples alone can require at least 2n/4 /3 observations. Given the circuit, the problem is complete for randomized polynomial time with one parallel batch of NP queries under bounded-error randomized reductions. At the same list length and a minimum gap of n−3 , sampling suffices for all higher orders if their upper thresholds correspond to collision probabilities of at least n−c for a fixed c > 0. The full problem is then complete for non-interactive statistical zero knowledge under deterministic reductions.

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Citation

Saman Farhat. “Encoding Parallel NP Computations in One Rényi Entropy Profile.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
