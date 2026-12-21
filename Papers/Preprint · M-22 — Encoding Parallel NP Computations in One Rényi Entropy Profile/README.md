# Encoding Parallel NP Computations in One Rényi Entropy Profile

**M-22 · Author-assessed preprint** · Saman Farhat · 21 pages

[PDF](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf) · Version 1.0

**Fields** [Computational Complexity](../../index.html?field=Computational%20Complexity) · [Complexity Classes](../../index.html?field=Complexity%20Classes) · [Information Theory](../../index.html?field=Information%20Theory) · [Entropy](../../index.html?field=Entropy)

A circuit’s output distribution has a sequence of Rényi entropies.

## Abstract

A circuit’s output distribution has a sequence of Rényi entropies. Give each order a pair of thresholds and promise that its entropy is either high or low, with the high orders forming an initial segment. How hard is it to decide whether that segment has odd length? We show that its parity can encode any polynomial-time decision based on a parallel batch of satisfiability queries. The circuit need only generate a uniform random archive and, on a rare independent √ event, replace it with the zero word. At the square output lengths n of the construction, all n threshold pairs are public and half a bit wide. Deciding parity from samples alone can require at least 2n/4 /3 observations. Given the circuit, the problem is complete for randomized polynomial time with one parallel batch of NP queries under bounded-error randomized reductions. At the same list length and a minimum gap of n−3 , sampling suffices for all higher orders if their upper thresholds correspond to collision probabilities of at least n−c for a fixed c > 0. The full problem is then complete for non-interactive statistical zero knowledge under deterministic reductions.

## Downloads

[Manuscript PDF](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25466224) · [Hexagon](https://hexagonmath.org/abs/2612.05142v1) · [LaTeX source on Hexagon](https://hexagonmath.org/src/2612.05142v1)

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Encoding Parallel NP Computations in One Rényi Entropy Profile.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [One sampler, several entropy tests](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf#page=1)
- [Encoding a batch of satisfiability queries](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf#page=3)
- [Reading a profile from its circuit](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf#page=5)
- [When collisions can be seen by sampling](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf#page=7)
- [Which tests are already hard at fixed length?](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf#page=9)
- [Which lists of counts can one sampler realize?](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf#page=11)
- [The membership-query obstruction at arbitrary depth](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf#page=15)
- [Complexity by regime and open comparisons](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf#page=17)
- [Two counts in one sampler](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf#page=17)
- [Three nested counts in four orders](Encoding%20Parallel%20NP%20Computations%20in%20One%20R%C3%A9nyi%20Entropy%20Profile.pdf#page=19)
