# M-03 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Counting revealing records with conditional Kolmogorov complexity”. Finite observed views of independent blocks, their likelihoods, and decoding the description of a posterior.

The companion is tied to manuscript edition `78aeb19d55c8e94c8a2c7ba36e5850f25489a2bccb2f7c77da158d7cc87786a4` and approved PDF SHA-256 `c4b5ec76aa062ec9c60714f03ad0515db27d848eced3e2684fbca53cb0d032f3`.

This export is untested after packaging changes. On the original frozen tree, elaboration stopped in the machine-model proof at a dependent case split. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.37.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
