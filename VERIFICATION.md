# Verification record

Date: 2026-06-18 (UTC)

Toolchain:

- Lean `v4.31.0`
- Mathlib `9a9483a92959bc92bd6a60176dd1fe597298c1f8`

Commands run from the repository root:

```bash
lake build CDCLean
lake env lean CDCLean/Audit.lean
rg -n '\bsorry\b|\badmit\b|\bnative_decide\b|^\s*(axiom|opaque|unsafe)\b' --glob '*.lean' .
```

Results:

- The complete library build succeeded (`1682` Lake jobs); only linter warnings were emitted.
- The source scan returned no matches.
- `#print axioms` reported exactly `propext`, `Classical.choice`, and `Quot.sound` for the final
  theorem `CDCLean.cycleDoubleCover_of_sixFlow` and for every audited critical intermediate
  theorem. In particular, there is no project-specific axiom and no native-decision axiom.

The final theorem treats Seymour's nowhere-zero integer 6-flow theorem as an explicit argument.
It does not formalize or assume a proof of Seymour's theorem inside this repository.
