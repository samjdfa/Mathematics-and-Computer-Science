# Scope and status

The exact Lean tree passed its independent Lean build, axiom audit and separate Lake reproduction.

## Correspondence

| Manuscript location | Lean location | What the link establishes |
|---|---|---|
| `lem:fibers` in `main.tex`, lines 290–322 | [Reach.trans](SFM26.lean#L10) (audited), [lift_link_route](SFM26.lean#L19) (audited) | Support only |
| `route` in `complete.tex`, lines 71–76 | [lift_link_route](SFM26.lean#L19) (audited) | Support only |
| `thm:mixing` in `mixing.tex`, lines 24–34 | Open in this snapshot | Open here |

The listed links are local correspondence leads. The full manuscript claims, directions and constants remain open wherever they are required beyond these declarations.

## Assumptions

The abstract route result assumes the fixed-fibre moves, the supplied witnesses shared by adjacent fibres, and legal switches at a shared tree. The route statement does not introduce transition probabilities.

## Next missing step

Identify the nonlazy tree kernel on each nonsingleton fibre with its graphic-matroid down-up walk, obtain the fixed-fibre energy estimate, and preserve the round order R(Pf).
