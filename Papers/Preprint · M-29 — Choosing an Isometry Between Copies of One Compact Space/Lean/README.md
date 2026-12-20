# Lean Formalization

**Partially formalized**

Saved checks cover selected finite-word and binary-stream results. Effective correspondence for arbitrary closed spaces remains open.

- **Compilation:** Passed
- **Axiom audit:** Passed
- **Correspondence:** Selected results

No public Lean source snapshot is currently available.


## Scope and reproducibility

The recorded build compiled one ordinary module. Its audit checked eight declarations. Three recorded claim rows match the manuscript edition. Run `lake build` and `lake env lean Audit.lean` with the pinned companion when it is released.

| Verified component | Audited declarations |
|---|---|
| Finite-word flip table | `unmap_map`, `map_unmap`, `prefix_agreement` |
| Prefix preservation | `map_stream_prefix`, `stream_prefix_agreement` |
| Stream bijection and first difference | `unmap_map_stream`, `map_unmap_stream`, `first_difference_preserved` |
