# M-25 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “High Smooth Collision Entropy versus Concentration on a Small Set”. Finite-law clipping under a total-variation constraint and the resulting collision bound.

The companion is tied to manuscript edition `dc4c813f89c02a9d8e102e2c98083572cd3fedde8ddd1a178489aeb1c50923d1` and approved PDF SHA-256 `feb34eebdb7b5507c2e898c42195122e3e954fef514c7481764365a1d464f4b1`.

The integer-allocation module stopped at an application type mismatch. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.37.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
