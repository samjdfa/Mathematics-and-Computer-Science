# M-05 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Different orientations with the same quasisymmetric B-function”. Finite frames, boundary-colouring constraints, and the counting machinery for comparing the completions of an orientation.

The companion is tied to manuscript edition `d5e491d19c484a26f413e402d982e47176fb72899bf06d17f6a4544eec2a9f90` and approved PDF SHA-256 `607a3bbf62696db457dce1b22d4f5c87da362d3d455e9fe4764c0213d2994bd2`.

The conditioned frame module stopped at an unavailable field on a right-inverse proof. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.37.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
