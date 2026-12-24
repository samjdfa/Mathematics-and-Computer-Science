# M-29 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Choosing an Isometry Between Copies of One Compact Space”. Node-dependent flips on finite Boolean words and binary streams. The declarations check inverse word maps, their prefix behaviour, inverse stream maps and first-difference preservation.

The companion is tied to manuscript edition `9dc7fb0473d3414a452d88c199d2fee699f05297aec1dfb0fd2e7ba22a204d4c` and approved PDF SHA-256 `0cd142a4cbd6209d51de85daebd97aa6a979aded94291959e862a48a6f60ec46`.

The exact Lean tree passed its independent Lean build, axiom audit and separate Lake reproduction. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.19.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
lake env lean Audit.lean
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
