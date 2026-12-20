# Persistent Barriers in Reconfiguration: The Complexity of Consecutive Low-Quality States

**RD-19 · Preliminary research** · Saman Farhat · 37 pages

[PDF](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf) · Version 1.0

**Fields** [Algorithms and Optimization](../../index.html?field=Algorithms%20and%20Optimization) · [Reconfiguration](../../index.html?field=Reconfiguration) · [Computational Complexity](../../index.html?field=Computational%20Complexity) · [Complexity Classes](../../index.html?field=Complexity%20Classes)

Two assignments can satisfy every clause even when changing one variable at a time forces a temporary violation.

## Abstract

Two assignments can satisfy every clause even when changing one variable at a time forces a temporary violation. How long must that violation last? Fix a quality threshold, and measure each route by its longest consecutive block below the threshold. The run width is the smallest such length over routes between the endpoints. For formulas with three distinct variables per clause and a constant bound on occurrences, suppose the best possible worst loss is exactly one clause. It is PSPACE- hard to distinguish formulas admitting a route with just one nonsatisfying position from formulas in which every route has a nonsatisfying block of length linear in the number of variables. The proof first tracks an interval of low-quality assignments through a verifier and its reductions to formulas. A further construction fixes the worst loss at one clause while preserving the lower bound on duration. For formulas with at most two literals per clause and satisfying endpoints, every threshold admits an optimal route that flips each differing variable once. At full satisfaction we compute the exact width in linear time. On Horn formulas with at most three literals per clause, deciding an input width bound at full satisfaction is NP-complete.

## Downloads

[Manuscript PDF](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf)

## Lean Formalization

**Partially formalized**. The paper and its Lean companion are versioned independently. [Lean evidence](Lean/README.md)

## Citation

Saman Farhat. “Persistent Barriers in Reconfiguration: The Complexity of Consecutive Low-Quality States.” Manuscript, version 1.0. [CITATION.cff](CITATION.cff)

## License

[CC BY 4.0 and ancillary terms](LICENSE.md)

## PDF contents

- [Introduction](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf#page=1)
- [Run width and the decision problem](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf#page=4)
- [When a decoder preserves a bad interval](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf#page=10)
- [Persistent barriers in binary q-CSP](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf#page=11)
- [Persistent barriers in E3-SAT](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf#page=16)
- [Bounded-occurrence E3-SAT](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf#page=21)
- [A limit of plurality decoding](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf#page=29)
- [Run width in 2-CNF and Horn formulas](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf#page=31)
- [Conclusion and open questions](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf#page=33)
- [Completeness walks for the clause chain](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf#page=34)
- [Index of notation](Persistent%20Barriers%20in%20Reconfiguration%EF%BC%9A%20The%20Complexity%20of%20Consecutive%20Low-Quality%20States.pdf#page=35)
