# Scope and status

The exact Lean tree passed its pinned Lean build and axiom audit. The separate Lake run timed out during pinned dependency setup. It did not establish a Lake build.

## Correspondence

| Manuscript location | Lean location | What the link establishes |
|---|---|---|
| `th:round` in `averaging.tex`, lines 39–86 | [update_total](SFM31.lean#L18) (audited), [iterate_error](SFM31.lean#L36) (audited), [eventually_no_transfer](SFM31.lean#L51) (audited), [rounded_transfer_ratio](SFM31.lean#L117) (audited), [roundTowardZero_error](SFM31.lean#L169) (audited) | Support only |
| `th:approx` in `approximation.tex`, lines 15–24 | Open in this snapshot | Open here |

The listed links are local correspondence leads. The full manuscript claims, directions and constants remain open wherever they are required beyond these declarations.

## Assumptions

The statements use finite vertices or edges, nonnegative error parameters and the specified positive grid or gain. Termination relies on the stated strict descent conditions.

## Next missing step

Instantiate the descent certificate for tied rounded choices and relate it to the graph Laplacian/Rayleigh bounds used in the approximation.
