# M-23 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “When does a root polytope attain the broken-circuit bound?”. Rank and cochain infrastructure for gluing the actual fan links in the broken-circuit comparison.

The companion is tied to manuscript edition `8aa264dc66fb1120cc5ca6ad2ceef78a7b930abccc3c3066cafc9486adb666a8` and approved PDF SHA-256 `2487b774e9cd08306011e6b70e5cfce3d2be89ad50a78885022083d293678305`.

This export is untested after packaging changes. On the original frozen tree, the circuit-ray module used an unavailable order field. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.19.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
lake env lean Audit.lean
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
