# Scope and status

A rewrite in the commutator module failed because the resulting motive did not type-check.

## Correspondence

| Manuscript location | Lean location | What the link establishes |
|---|---|---|
| `thm:contraction` in `shared/body.tex`, lines 72–78 | [finite_feedback_contraction](QuantumPath/ShortContraction.lean#L354) | Support only |
| `thm:main` in `shared/body.tex`, lines 84–102 | Open in this snapshot | Open here |

The listed links are local correspondence leads. The full manuscript claims, directions and constants remain open wherever they are required beyond these declarations.

## Assumptions

The feedback declaration quantifies over a finite path size and distinct starting and target sites. The manuscript’s path endpoint and distance conditions still matter for its quantitative bound.

## Next missing step

Derive the one-wait endpoint estimate with the exact contraction factor before iterating it in the feedback argument.
