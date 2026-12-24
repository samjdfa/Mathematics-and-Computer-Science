# M-26 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Avoiding One Star in a Random Spanning-Tree Walk”. A conditional lifting of guard-link routes to compatible state routes, with explicit reachability and motion primitives.

The companion is tied to manuscript edition `99ba758b7f5ed8974599f6388083d4850d27d8b8d3d38538f4859c5b491391bd` and approved PDF SHA-256 `1986114e37d98ba7af0201efbdb052469fdaa9913e77035c8714c8ff65721ba4`.

The exact Lean tree passed its independent Lean build, axiom audit and separate Lake reproduction. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.19.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
lake env lean Audit.lean
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
