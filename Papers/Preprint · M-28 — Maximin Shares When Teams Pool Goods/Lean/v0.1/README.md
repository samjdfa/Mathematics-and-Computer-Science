# M-28 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Maximin Shares When Teams Pool Goods”. Additive finite-good splitting and the counting lemma for disjoint teams. The source preserves value under a split, bounds awards and constructs a minimizing split.

The companion is tied to manuscript edition `1f8b0c5033b2d824545c9ce67b95a845fb668b13de0b0e70ce35aa95f62daada` and approved PDF SHA-256 `f362955d8a71470347a825f5404a0d3ac1bc61a98b970f997f539a786cb1ef95`.

The exact Lean tree passed its pinned Lean build and axiom audit. The separate Lake reproduction stopped at the pinned ProofWidgets dependency setup. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.19.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
lake env lean Audit.lean
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
