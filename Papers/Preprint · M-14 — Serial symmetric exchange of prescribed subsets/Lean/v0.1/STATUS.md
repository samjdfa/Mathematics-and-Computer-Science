# Scope and status

This export is untested after packaging changes. On the original frozen tree, the recorded check stopped at an identifier parsed as a keyword in the trade-minor module.

## Correspondence

| Manuscript location | Lean location | What the link establishes |
|---|---|---|
| `th:threshold` in `sections/introduction.tex`, lines 59–64 | [threshold_positive](P1_PrescribedSubsets/Proofs/Ordered.lean#L99) | Support only |
| `lem:partition` in `sections/partners.tex`, lines 74–102 | Open in this snapshot | Open here |

The listed links are local correspondence leads. The full manuscript claims, directions and constants remain open wherever they are required beyond these declarations.

## Assumptions

The threshold declaration quantifies over a matroid and specific subsets. Its hypotheses on the subsets and the finiteness of the ground data remain part of the interface.

## Next missing step

Establish that the finite feasible partition splits into strictly smaller instances under the original hypotheses, then join their exchange sequences.

## Packaging changes

`P1_PrescribedSubsets/Demo.lean` — omit standalone exploratory or executable demo module.
Earlier checks describe the original frozen revision. This changed tree has no new Lean check.
