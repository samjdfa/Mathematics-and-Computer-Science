# Bit retrieval on a quantum path in linear evolution time

Saman Farhat

**Papers · M-19**

**Primary subject**  
Quantum Algorithms and Information / Quantum Dynamics

**Secondary subject**  
Quantum Algorithms and Information / Quantum Algorithms

[Manuscript PDF](Bit%20retrieval%20on%20a%20quantum%20path%20in%20linear%20evolution%20time.pdf)

## Abstract

A particle moves along a path whose sites store bits. Each position measurement allows a local read and leaves the particle at the observed site. Given an address, how quickly can a controller read its bit by choosing when to measure? For a quantum walk with fixed nearest-neighbor coupling, our rule chooses waits from the distance to the target and retrieves the bit with probability one. Its expected evolution time is at most linear in path length, and its expected number of measurements is at most logarithmic. Each wait decreases the expected square root of the remaining distance by at least a fixed fraction, even at an endpoint. Information saved before the query may let a controller answer without visiting the site. At any fixed error below one half, retrieval still requires linear worst-case mean evolution time if the classical or quantum summary, including correlated reference memory, has sublinear size.

## Lean Formalization

**Formalization in progress**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Earlier manuscript attribution

The earlier version listed Farzad Didehvar as coauthor. Saman Farhat is the sole author of this version by agreement.

[Preprint numerical supplement](Supplementary/ESM_1.pdf)

[Numerical data](Supplementary/numerical_results.csv)

[Numerical dependencies](Supplementary/requirements.txt)

[Numerical reproduction](Supplementary/diagnostics.py)

[Numerical validation data](Supplementary/validation_results.json)

## Citation

Saman Farhat. “Bit retrieval on a quantum path in linear evolution time.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
