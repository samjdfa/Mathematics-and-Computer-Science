# M-24 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Ordered spins on gain graphs: Reconstruction, positivity and chromatic roots”. Finite profile tables and reconstruction interfaces for ordered spins on gain graphs.

The companion is tied to manuscript edition `bda9a3911895960f356636369ee60f5ba7b2254ee4947cb843c365183ac33689` and approved PDF SHA-256 `c366321ece71024a0af1c8adeadf41e1df7f905559dc9464569d8e33ec7b349f`.

The closure module stopped at an application type mismatch. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.37.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
