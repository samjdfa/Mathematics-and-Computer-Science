# Scope and status

This export is untested after packaging changes. On the original frozen tree, the circuit-ray module used an unavailable order field.

## Correspondence

| Manuscript location | Lean location | What the link establishes |
|---|---|---|
| `l:cm` in `main.tex`, lines 247–281 | [links_exact_union](OrientationPapers/BoundaryLinkGluing.lean#L167) | Support only |
| `ma:fan` in `main.tex`, lines 215–229 | Open in this snapshot | Open here |

The listed links are local correspondence leads. The full manuscript claims, directions and constants remain open wherever they are required beyond these declarations.

## Assumptions

The gluing theorem has explicit hypotheses on the two subcomplexes and their link data. The geometric instance and the recursive carrier certificate require separate justification.

## Next missing step

Construct the boundary-shelling step in the actual fan, including the rank-one and empty-carrier cases, then discharge the gluing hypotheses.

## Packaging changes

`Explore.lean` — omit standalone exploratory or executable demo module.
Earlier checks describe the original frozen revision. This changed tree has no new Lean check.
