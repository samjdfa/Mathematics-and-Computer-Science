# Scope and status

The exact Lean tree passed its independent Lean build, axiom audit and separate Lake reproduction.

## Correspondence

| Manuscript location | Lean location | What the link establishes |
|---|---|---|
| `lem:tables` in `main.tex`, lines 338–363 | [unmap_map](SFM29.lean#L20) (audited), [map_unmap](SFM29.lean#L30) (audited), [prefix_agreement](SFM29.lean#L50) (audited), [map_stream_prefix](SFM29.lean#L77) (audited), [unmap_map_stream](SFM29.lean#L115) (audited), [first_difference_preserved](SFM29.lean#L134) (audited) | Support only |
| `lem:encode` in `main.tex`, lines 511–531 | Open in this snapshot | Open here |
| `lem:list` in `main.tex`, lines 566–590 | Open in this snapshot | Open here |
| `thm:main` in `main.tex`, lines 252–264 | Open in this snapshot | Open here |

The listed links are local correspondence leads. The full manuscript claims, directions and constants remain open wherever they are required beyond these declarations.

## Assumptions

The flip is an arbitrary function on source prefixes. These assertions are about the ambient word or stream operation. Applying them to particular occupied cylinders and effective names needs the manuscript’s representation arguments.

## Next missing step

Connect the actual occupied-prefix coding to the effective uniform index translation.
