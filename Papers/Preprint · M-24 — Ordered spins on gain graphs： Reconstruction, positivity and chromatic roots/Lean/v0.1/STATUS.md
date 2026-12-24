# Scope and status

The closure module stopped at an application type mismatch.

## Correspondence

| Manuscript location | Lean location | What the link establishes |
|---|---|---|
| `prop:rec` in `SAF-unified-v4.tex`, lines 445–470 | [SameReducedTable.vertex_count](Saf/TableInformation.lean#L29) | Support only |
| `thm:table` in `SAF-unified-v4.tex`, lines 596–633 | [table_profile_formula](Saf/Table.lean#L53) | Support only |

The listed links are local correspondence leads. The full manuscript claims, directions and constants remain open wherever they are required beyond these declarations.

## Assumptions

The table calculation quantifies over finite vertex, edge, spin and gain types. The reconstruction needs the manuscript’s graph equivalence and retains isolated vertices.

## Next missing step

Recover the actual gain-graph data from equality of tables with the correct equivalence, including isolated vertices.
