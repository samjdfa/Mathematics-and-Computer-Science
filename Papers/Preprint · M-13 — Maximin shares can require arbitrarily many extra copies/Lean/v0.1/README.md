# M-13 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Maximin shares can require arbitrarily many extra copies”. A finite goods-and-valuations construction with formal statements for the extra-copy bound.

The companion is tied to manuscript edition `470e35202871e82fcc343ba3749709c5eaea88b093a014c7b43fdc5d7d86e2d4` and approved PDF SHA-256 `6f52f354aa347c5da09a861eb0c202cbd936258626a25806cbbfb9c0d7e653c3`.

Lean reported a parser error in the ordinary-share covering argument. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.19.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
lake env lean Audit.lean
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
