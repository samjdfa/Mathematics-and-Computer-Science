# M-14 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Serial symmetric exchange of prescribed subsets”. Matroid exchange infrastructure for the positive threshold and the prescribed-subset decomposition.

The companion is tied to manuscript edition `fc5dbcb9a94a9b59739b2e8343891abb82b51d9b81aff3dc428faf81f59d8bf2` and approved PDF SHA-256 `f28971bfe1053e9e78bb913a710e3e2e925fad33d7c2d6dfa01fef239d8917a8`.

This export is untested after packaging changes. On the original frozen tree, the recorded check stopped at an identifier parsed as a keyword in the trade-minor module. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.19.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
lake env lean P1_PrescribedSubsets/Audit.lean
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
