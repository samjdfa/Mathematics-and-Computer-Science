# M-19 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Bit retrieval on a quantum path in linear evolution time”. One-wait and finite feedback control on a finite quantum path.

The companion is tied to manuscript edition `040e0e300a4dfa043cdf459a42c76b8562aed2a51a0c047b9f4cc3c91b0ea883` and approved PDF SHA-256 `40559b9f3adc4e083d73d9291131f52da8f1f84fc1a3d00e4beed7330587ed74`.

A rewrite in the commutator module failed because the resulting motive did not type-check. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.37.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
