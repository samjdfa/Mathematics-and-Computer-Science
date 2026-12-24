# Scope and status

The reserve-code module had an unsolved proof goal.

## Correspondence

| Manuscript location | Lean location | What the link establishes |
|---|---|---|
| `lem:code` in `reserve.tex`, lines 29–58 | [cell_card_le](RB_RandomBases/Proofs/ReserveCode.lean#L79), [pairEval_surjective](RB_RandomBases/Proofs/ReserveCode.lean#L24), [reserve_cover_of_bound](RB_RandomBases/Proofs/ReserveCode.lean#L160) | Support only |
| `th:main` in `main.tex`, lines 76–86 | Open in this snapshot | Open here |

The listed links are local correspondence leads. The full manuscript claims, directions and constants remain open wherever they are required beyond these declarations.

## Assumptions

The reserve bound uses a finite field and nonempty dimension. The candidate row-evaluation argument needs a pair of nonzero rows with disjoint supports.

## Next missing step

Settle the surviving-pair calculation on the actual finite field, then link it to the conditional basis law under the protected block.
