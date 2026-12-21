# Hidden-bits statistical zero knowledge with few opening rules

**M-10 · Author-assessed preprint** · Saman Farhat · 17 pages

[PDF](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf) · Version 1.0

**Fields** [Computational Complexity](../../index.html?field=Computational%20Complexity) · [Proof Systems](../../index.html?field=Proof%20Systems) · [Information Theory](../../index.html?field=Information%20Theory) · [Information Leakage](../../index.html?field=Information%20Leakage)

In a hidden-bits proof, only the prover sees the whole random string.

## Abstract

In a hidden-bits proof, only the prover sees the whole random string. The positions it chooses to reveal can tell the verifier something about bits that stay hidden. Does this choice let the prover establish more than it could with a public random string? We show that the two settings give exactly the same class of problems with one-message statistical zero-knowledge proofs when the honest prover chooses among at most four opening rules. The prover can use the whole string to choose a rule. Each rule can adapt to the values it reads and must reveal every bit it reads. The verifier is deterministic, an honest proof succeeds with probability at least 2/3, and a false statement is accepted with probability at most 1/3. The four rules may overlap arbitrarily. Polynomially many rules are allowed if all open a common block, may open one additional shared bit, and otherwise read disjoint groups of positions. The proof starts from a simulated transcript that the verifier accepts. It keeps the opened bits and replaces the missing ones by fair coin flips. With four rules the reconstructed string retains enough randomness on true inputs to distinguish them from false inputs by entropy. An example with 64 rules reverses the entropy comparison.

## Downloads

[Manuscript PDF](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25466168) · [Hexagon](https://hexagonmath.org/abs/2612.05091v1) · [LaTeX source on Hexagon](https://hexagonmath.org/src/2612.05091v1)

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Hidden-bits statistical zero knowledge with few opening rules.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [What an opening tells the verifier](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf#page=1)
- [Opening rules and the entropy test](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf#page=2)
- [Four privately chosen opening rules](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf#page=4)
- [Many rules with shared positions](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf#page=6)
- [When fair completion reverses the entropy comparison](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf#page=8)
- [Reproducing the choice of positions](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf#page=9)
- [The information used to choose an opening](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf#page=11)
- [The cost of choosing positions in a Hamiltonian-cycle proof](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf#page=12)
- [Related models and open questions](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf#page=15)
- [The scalar inequality for four trees](Hidden-bits%20statistical%20zero%20knowledge%20with%20few%20opening%20rules.pdf#page=16)
