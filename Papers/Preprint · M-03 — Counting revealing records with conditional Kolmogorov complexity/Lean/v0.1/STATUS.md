# Scope and status

This export is untested after packaging changes. On the original frozen tree, elaboration stopped in the machine-model proof at a dependent case split.

The inherited source comments still identify unchecked work. The locations below are implementation leads.

## Correspondence

| Manuscript location | Lean location | What the link establishes |
|---|---|---|
| `lem:tier` in `kolmogorov-text/thresholds.tex`, lines 21–37 | [viewedPosterior_factor](ConditionalKolmogorov/ProductExperiment.lean#L33), [decodeEncodedPosterior_correct](ConditionalKolmogorov/RecordEncoding.lean#L89) | Support only |

The listed links are local correspondence leads. The full manuscript claims, directions and constants remain open wherever they are required beyond these declarations.

## Assumptions

The finite observation alphabet and the bit law are the ones in the Lean interfaces. The factorization uses the product experiment and the given visibility map.

## Next missing step

Connect the likelihood of one observed block to the conditional description-length comparison used by the tier bound.

## Packaging changes

`ConditionalKolmogorov.lean` — replace one internal manuscript reference in comments with the public ID. `ConditionalKolmogorov/Counting.lean` — replace one internal manuscript reference in comments with the public ID. `ConditionalKolmogorov/Envelope.lean` — replace one internal manuscript reference in comments with the public ID. `ConditionalKolmogorov/Model.lean` — replace one internal manuscript reference in comments with the public ID. `ConditionalKolmogorov/Names.lean` — replace one internal manuscript reference in comments with the public ID. `ConditionalKolmogorov/Tail.lean` — replace one internal manuscript reference in comments with the public ID. `ConditionalKolmogorov/Tier.lean` — replace one internal manuscript reference in comments with the public ID.
Earlier checks describe the original frozen revision. This changed tree has no new Lean check.
