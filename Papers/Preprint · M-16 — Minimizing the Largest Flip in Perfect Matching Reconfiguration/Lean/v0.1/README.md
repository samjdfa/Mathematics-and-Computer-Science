# M-16 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Minimizing the Largest Flip in Perfect Matching Reconfiguration”. The finite affine reduction and the cap of the constructed reconfiguration graph.

The companion is tied to manuscript edition `897cff8584681f0afa7a320153343900d0900c2305c17bd646b200d3277d4ee8` and approved PDF SHA-256 `17fe4fa7e03cffa7cfe9d9974c6786cd5e3e9ad9a85003b9d23e522b0b5a5fd8`.

The recorded setup did not recognize the requested Lean version, so it did not test this source tree. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.37.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
