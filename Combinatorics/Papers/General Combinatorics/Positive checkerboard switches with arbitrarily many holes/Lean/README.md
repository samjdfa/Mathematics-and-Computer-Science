# Lean Formalization

**Partially formalized**

Selected finite-grid results cover positive switches, the checkerboard construction and hole count, regular pairs, arbitrary switch orders and shortest paths. Continuous simple connectivity remains outside the verified scope.

- **Compilation:** Passed
- **Axiom audit:** Passed
- **Correspondence:** Selected results

No public Lean source snapshot is currently available.


## Scope and reproducibility

The pinned snapshot built eight modules. The recorded axiom audit checked 308 theorems in seven proof modules. Run `lake build` and `lake env lean Checkerboards/Audit.lean` with the released toolchain and dependency pins when the companion is released.

### Proof module dependencies

![Module imports from the audited checkerboard snapshot](proof-dependencies.png)

Arrows point from the imported module to the module that imports it.
