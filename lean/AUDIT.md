# Kernel axiom audit

Lean reported dependencies for 2 distinct declarations in 2 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 17.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Billiards.Arc.corollary_22_1` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Billiards.Jet.theorem_21_1` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
