# Maximin shares can require arbitrarily many extra copies

**M-13 · Author-assessed preprint** · Saman Farhat · 40 pages

[PDF](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf) · Version 1.0

**Fields** [Game Theory](../../index.html?field=Game%20Theory) · [Fair Division](../../index.html?field=Fair%20Division) · [Algorithms and Optimization](../../index.html?field=Algorithms%20and%20Optimization) · [Discrete Optimization](../../index.html?field=Discrete%20Optimization)

An agent’s maximin share (MMS) is the most they can guarantee by dividing the goods into one bundle per agent and choosing last.

## Abstract

An agent’s maximin share (MMS) is the most they can guarantee by dividing the goods into one bundle per agent and choosing last. Can we give everyone this much by copying one good? We show that no fixed number of extra copies suffices, even if we may copy the same good repeatedly for different agents. For every sufficiently large n, we divide n agents into two nearly equal groups with additive valuations on 3n goods. Both groups rank the goods in the same order, allowing ties, and value each good arbitrarily close to one third. Each group can divide the goods into n triples worth exactly one apiece. Yet meeting all these shares requires Ω(log∗ n) extra copies, where log∗ is the iterated logarithm. We adapt two competing trees from OpenAI’s work on bin packing to force more triples into one group than it has agents. For every fixed integer h ≥ 1, we also give examples where no disjoint allocation meets the shares computed with n + h bundles. When each agent has an MMS partition into triples, we prove an upper bound of O(log n) extra copies for the original shares, with at most one extra copy per good.

## Downloads

[Manuscript PDF](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25466361) · [Hexagon](https://hexagonmath.org/abs/2612.05282v1) · [LaTeX source on Hexagon](https://hexagonmath.org/src/2612.05282v1)

## Lean Formalization

**v0.1 preliminary formalization snapshot**. Build failed, axiom audit pending, independent Lake reproduction no independent pass recorded. The scope guide lists the checked results and open parts. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Maximin shares can require arbitrarily many extra copies.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [Introduction](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=1)
- [Related work and examples](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=4)
- [Bin packing and maximin shares](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=8)
- [Two trees sharing the same quotas](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=10)
- [How can one good help two triples?](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=12)
- [From one missing good to thirty recipients](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=14)
- [The numerical construction](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=17)
- [The goods and the two valuations](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=19)
- [How each group can divide all the goods](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=21)
- [What survives when we allow copies?](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=23)
- [How many triples need the same group?](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=25)
- [How large an instance do we need?](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=26)
- [From ranks back to goods, with copies](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=27)
- [An upper bound when every divider can use triples](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=28)
- [The cost of closing a shortfall](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=29)
- [Growing the two trees](Maximin%20shares%20can%20require%20arbitrarily%20many%20extra%20copies.pdf#page=30)
