# Maximin shares can require arbitrarily many extra copies

Saman Farhat

**Papers · M-13**

**Primary subject**  
Game Theory / Fair Division

**Secondary subject**  
Algorithms and Optimization / Discrete Optimization

[Manuscript PDF](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf)

## Abstract

An agent’s maximin share (MMS) is the most they can guarantee by dividing the goods into one bundle per agent and choosing last. Can we give everyone this much by copying one good? We show that no fixed number of extra copies suffices, even if we may copy the same good repeatedly for different agents. For every sufficiently large n, we divide n agents into two nearly equal groups with additive valuations on 3n goods. Both groups rank the goods in the same order, allowing ties, and value each good arbitrarily close to one third. Each group can divide the goods into n triples worth exactly one apiece. Yet meeting all these shares requires Ω(log∗ n) extra copies, where log∗ is the iterated logarithm. We adapt two competing trees from OpenAI’s work on bin packing to force more triples into one group than it has agents. For every fixed integer h ≥ 1, we also give examples where no disjoint allocation meets the shares computed with n + h bundles. When each agent has an MMS partition into triples, we prove an upper bound of O(log n) extra copies for the original shares, with at most one extra copy per good.

## Lean Formalization

**Partially formalized**. A partial formalization exists. Its recorded build failed. Axiom audit and manuscript correspondence remain pending.

[Lean coverage](Lean/README.md)

## Citation

Saman Farhat. “Maximin shares can require arbitrarily many extra copies.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
