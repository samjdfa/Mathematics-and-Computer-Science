# M-21 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Serial symmetric exchange in random bases with a prescribed order”. Reserve construction over a finite field and the interfaces for paired random bases.

The companion is tied to manuscript edition `5f0b5414ae6a34879b8e0e7ec14f79e635cdbf329684dd498f15caa28f483749` and approved PDF SHA-256 `27205e78957aa5248ddf61a1f5eedc1a9a1c4324fa590f40817ad9f28941f868`.

The reserve-code module had an unsolved proof goal. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.19.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
lake env lean RB_RandomBases/Audit.lean
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
