# M-30 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Keeping Colours Frequent with Finite Memory”. Mixture stability, a mass bound after deleting colours, and finite counting for periodic replies across offers.

The companion is tied to manuscript edition `4f88b1d04cd812147690edb68a3ca627623fb3fd6813c5a19db1238377535fb1` and approved PDF SHA-256 `9a68dab3f0e206c4a87a516860c3f3c5de3550ccbe3eddff209814d41a3e7be7`.

The exact Lean tree passed its pinned Lean build and axiom audit. The separate Lake reproduction stopped at the pinned ProofWidgets dependency setup. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.19.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
lake env lean Audit.lean
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
