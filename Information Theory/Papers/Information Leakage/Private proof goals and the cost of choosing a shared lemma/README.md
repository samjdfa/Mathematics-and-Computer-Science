# Private proof goals and the cost of choosing a shared lemma

Saman Farhat

**Papers · M-17**

**Primary subject**  
Information Theory / Information Leakage

**Secondary subject**  
Logic and Computability / Proof Theory

[Manuscript PDF](Private%20proof%20goals%20and%20the%20cost%20of%20choosing%20a%20shared%20lemma.pdf)

## Abstract

Asking for a lemma shared by two proof goals lets a colleague help with either one. The request can still favour one goal if someone aiming at that goal would ask for the lemma more often. How many private lookups does it take to limit the colleague’s chance of guessing a uniformly chosen goal? A lookup returns the complete neighbour list of any named vertex in a graph of goals and shared lemmas. We join 4d ordinary vertices to all d hubs, for even d ≥ 2, and pair vertices within each type. We then replace every vertex by m ≥ 1 copies and each edge by an arbitrary pairing of its endpoint copies. With the graph known to the colleague, choosing a random neighbour gives a guessing probability approaching 4/5 as d grows. For every fixed ceiling from 1/2 to strictly below 4/5, the optimal worst-graph mean lookup cost is of order min{d, m}. Interleaving a neighbour scan with samples from distant lists attains this cost and makes the two endpoints equally plausible. The lower bound holds for a uniform goal on one labelled graph that can depend on the policy.

## Lean Formalization

**Formalization in progress**. The paper and its Lean companion are versioned independently.

[Lean coverage](Lean/README.md)

## Citation

Saman Farhat. “Private proof goals and the cost of choosing a shared lemma.” Manuscript, version 1.0.

[Citation metadata](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)
