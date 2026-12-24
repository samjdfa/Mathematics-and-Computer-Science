# M-04 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Diligent Reducibility on Cantor Space”. Propagation along a finite cycle of cells. Given a return equation and the supplied pairwise relation, an XOR label is determined throughout the cycle. A separate result puts eventual evidence for all cells on the cycle at one common stage.

The companion is tied to manuscript edition `1f4e82b6fb83424de799fc8627cafc2aa303ab72a38ec3733e4ca3279ec80ee6` and approved PDF SHA-256 `469c081a784cb89b3aa334c0cfbb083d3042a1622a0015cb4f127ab71d40202b`.

The exact Lean tree passed its independent Lean build, axiom audit and separate Lake reproduction. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.19.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
lake env lean Audit.lean
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
