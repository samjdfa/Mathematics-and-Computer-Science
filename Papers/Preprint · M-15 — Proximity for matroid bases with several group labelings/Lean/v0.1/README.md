# M-15 Lean companion · v0.1

Preliminary formalization snapshot. See the scope guide for the declarations covered and the open manuscript claims.

A source companion to “Proximity for matroid bases with several group labelings”. Presented matroid bases and the group-label proximity reduction.

The companion is tied to manuscript edition `35ed4fb8975f7ee4a70efbcd6c751adb8d0e9eb6afaf98812976bba67fc9d7f8` and approved PDF SHA-256 `57a9843b125447c8562743c761b0ee796da95296a0901fe946bc0f1b59c0d6f6`.

The recorded check stopped at a parser error in the reduction module. The scope and remaining implications are in [STATUS.md](STATUS.md).

## Reproduce

From this directory, use Lean `leanprover/lean4:v4.19.0` and the dependency revisions in [lake-manifest.json](lake-manifest.json). Start with a clean build directory. Keep the existing toolchain and dependency pins when comparing outcomes.

```sh
lake build
lake env lean P2_GroupLabelProximity/Audit.lean
```

The registered manuscript is by Saman Farhat and is licensed under CC BY 4.0. The original Lean material in this companion is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE.md) for attribution and dependency terms.
