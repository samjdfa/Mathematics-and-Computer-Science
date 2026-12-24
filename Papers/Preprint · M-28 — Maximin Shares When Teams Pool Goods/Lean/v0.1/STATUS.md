# Scope and status

The exact Lean tree passed its pinned Lean build and axiom audit. The separate Lake reproduction stopped at the pinned ProofWidgets dependency setup.

## Correspondence

| Manuscript location | Lean location | What the link establishes |
|---|---|---|
| `thm:pairs` in `main.tex`, lines 128–130 | [combine_disjoint_teams](SFM28.lean#L72) (audited) | Support only |
| `cor:split` in `main.tex`, lines 176–190 | [split_preserves_value](SFM28.lean#L19) (audited), [minimizing_split_bounds](SFM28.lean#L37) (audited), [minimizing_split_exists](SFM28.lean#L49) (audited) | Support only |
| `lem:spare` in `main.tex`, lines 149–154 | Open in this snapshot | Open here |

The listed links are local correspondence leads. The full manuscript claims, directions and constants remain open wherever they are required beyond these declarations.

## Assumptions

The value function is additive over finite sets. The split uses the stated partition conditions, and the team result assumes the disjointness given by its interface.

## Next missing step

Derive the per-good stock transfer in the spare-allocation case and connect it to the attendance aggregation.
