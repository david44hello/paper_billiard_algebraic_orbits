<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs independently. Comparator matched both results to their standalone Lean statements.**

**Partial formalization.** Of the 19 numbered theorems and corollaries, this package proves Theorem 21.1 and Corollary 22.1. The other 17, including the classification in Theorem 3.1, are outside its scope.

Both proofs use only Lean’s three standard axioms. Neither assumes an external result.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean verified both proofs. | Passed |
| nanoda | An independent proof checker accepted both proofs. | Passed |
| Comparator | Both proved theorems match their standalone Lean statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_billiard_algebraic_orbits/
<!-- LIVE-LINKS-END -->

# Recovering chord length and matching analytic ovals

Dave Goel · [Ellipses Are the Only Convex Analytic Billiard Tables with an Integrable Band and Algebraic Bounces](https://doi.org/10.5281/zenodo.25769795)

The [claim map](CLAIM_MAP.tsv) lists the 19 numbered theorems and corollaries. The two parts of Theorem D in the introduction summarize Theorem 21.1 and Corollary 22.1. The introductory summaries, propositions and lemmas have no separate rows.

Theorem numbers as in version 1 of the paper.

## Theorem 21.1 · A finite test for chord length

Take two disjoint open arcs of a noncircular strictly convex regular real analytic closed plane oval. Use regular real analytic parametrizations on nonempty open intervals. Let D be the Euclidean distance between the two moving points.

Use the mixed derivatives of D of orders 1 through 5 in the first parameter and 1 through 22 in the second. The theorem gives a rational expression over the complex numbers for the germ of D in these 110 quantities. The expression may depend on the arcs. Its denominator may vanish at an individual point but is nonzero as a germ.

On an open dense subset of the parameter rectangle the same data also determine the numerical chord length among all competing complex planar Taylor coefficients of the corresponding orders. A competing truncated length series must have nonzero constant term. Its square must equal the squared separation through the specified orders, using the complex bilinear product without conjugation. The comparison tests any supplied series for either sign of the constant root. The conclusion concerns that constant term. The theorem also proves both assertions with the orders exchanged, with a common open dense set for the two numerical assertions.

## Corollary 22.1 · Rigidity from a function of two parameters

Take two pairs of disjoint open arcs, each pair on one strictly convex regular real analytic closed plane oval. The first arcs share a nonempty open parameter interval I. The second arcs share a nonempty open parameter interval J. The intervals may overlap or coincide. All four parametrizations are real analytic with nowhere-zero velocity. On each oval, form the distance between the two moving points and differentiate once in each parameter.

If the **signed** mixed derivatives agree on a nonempty open rectangle inside I × J, a single Euclidean isometry matches both pairs pointwise on all of I and J and carries the entire first oval onto the second. Circles and reflected images are included.

The Lean proof of the corollary does not use Theorem 21.1, although the proof in the paper does. The [standalone statements](RegistryChallenge.lean) give all hypotheses. The [audit](AUDIT.md) lists the axioms used by each proof.

## What to read

- [Definitions](Billiards/Defs.lean) specify the oval, lifted arc parameters, mixed derivative, Euclidean isometry and all three matching conditions for the first arcs, the second arcs and the full ovals.
- [ChordDefs.lean](Billiards/ChordDefs.lean) defines the two derivative rectangles, rational germ identities and complex competing jets.
- [JetConclusion.lean](Billiards/JetConclusion.lean) proves `Billiards.Jet.theorem_21_1`.
- [ArcRigidity.lean](Billiards/ArcRigidity.lean) proves `Billiards.Arc.corollary_22_1`.
- [Guide](WHAT_TO_READ.md) explains both the finite Taylor test and the two reference points used to recover the global coordinate changes.

## Reproduce the checks

Use Lean 4.37.1 with the pinned Mathlib revision. Run these commands from this directory, keeping the repository layout intact.

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

The first command checks the recorded files, builds the project and audits the solution. The last command compares the solution with the standalone statements and includes nanoda. The template in `RegistryChallenge.lean` deliberately leaves two proofs open. The solution imports the proved statements from the library and never imports the template.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved for the new material. See [LICENSE](../LICENSE) and the [Tau Ceti notice](third_party/TauCeti.md) for the external interval-integral theorem.
