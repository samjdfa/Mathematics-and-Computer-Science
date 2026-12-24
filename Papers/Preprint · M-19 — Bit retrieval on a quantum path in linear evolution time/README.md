# Bit retrieval on a quantum path in linear evolution time

**M-19 · Author-assessed preprint** · Saman Farhat · 18 pages

[PDF](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf) · Version 1.0

**Fields** [Quantum Algorithms and Information](../../index.html?field=Quantum%20Algorithms%20and%20Information) · [Quantum Dynamics](../../index.html?field=Quantum%20Dynamics) · [Quantum Algorithms](../../index.html?field=Quantum%20Algorithms)

A particle moves along a path whose sites store bits.

## Abstract

A particle moves along a path whose sites store bits. Each position measurement allows a local read and leaves the particle at the observed site. Given an address, how quickly can a controller read its bit by choosing when to measure? For a quantum walk with fixed nearest-neighbor coupling, our rule chooses waits from the distance to the target and retrieves the bit with probability one. Its expected evolution time is at most linear in path length, and its expected number of measurements is at most logarithmic. Each wait decreases the expected square root of the remaining distance by at least a fixed fraction, even at an endpoint. Information saved before the query may let a controller answer without visiting the site. At any fixed error below one half, retrieval still requires linear worst-case mean evolution time if the classical or quantum summary, including correlated reference memory, has sublinear size.

## Downloads

[Manuscript PDF](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25466208) · [Hexagon](https://hexagonmath.org/abs/2612.05130v1) · [LaTeX source on Hexagon](https://hexagonmath.org/src/2612.05130v1)

- [Preprint numerical supplement](Supplementary/ESM_1.pdf) (4 pages)

- [Numerical data](Supplementary/numerical_results.csv)

- [Numerical dependencies](Supplementary/requirements.txt)

- [Numerical reproduction](Supplementary/diagnostics.py)

- [Numerical validation data](Supplementary/validation_results.json)

## Lean Formalization

**v0.1 preliminary formalization snapshot**. Build failed, axiom audit pending, independent Lake reproduction no independent pass recorded. The scope guide lists the checked results and open parts. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Bit retrieval on a quantum path in linear evolution time.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [Introduction](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf#page=1)
- [The path and the access model](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf#page=2)
- [The policy and its guarantees](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf#page=3)
- [Time and measurement bounds](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf#page=5)
- [Proof of the uniform contraction](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf#page=7)
- [A lower bound with retained information](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf#page=12)
- [Finite-size evolution and measurement costs](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf#page=15)
- [Conclusion](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf#page=16)
- [A bound for small timing errors](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf#page=17)

## Earlier manuscript attribution

The earlier version listed Farzad Didehvar as coauthor. Saman Farhat is the sole author of this version by agreement.
