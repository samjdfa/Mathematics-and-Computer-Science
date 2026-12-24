# M-31 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Where to Break Paths to Minimize the Spectral Gap”. Finite averaging and rounding primitives, including error bounds and a conditional descent-to-termination argument.

The companion is tied to manuscript edition `1aca868254293ef249f9a0e8c5eac14a535d17bbb6607babc00bfffc4dcc8012` and approved PDF SHA-256 `01f9eb713378acae20a5b64cc3f96f2d6708c6663fe2129342d1ecf3be552d4a`.

The exact Lean tree passed its pinned Lean build and axiom audit. The separate Lake run timed out during pinned dependency setup. It did not establish a Lake build. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.19.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
lake env lean Audit.lean
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
