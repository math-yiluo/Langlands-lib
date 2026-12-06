# Termwise acyclic complexes compute derived pushforward

Module `StacksFrontier.AlgebraicGeometry.DerivedAcyclic.Pushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact, quasi-separated morphism of schemes `f : X ⟶ S`, let `K` be an integer-indexed complex of quasi-coherent modules whose terms are all right acyclic for `f_*`. Then `isIso_to_rightDerived_of_termwise_acyclic` (Tag 0G9N) proves that the termwise direct image represents derived direct image: the canonical comparison `α` to any right derived pushforward `Rf` is invertible at `K`. No boundedness of `K` is required.

The proof checks each cohomology map after restricting to affine opens of the target. Restriction along those open immersions is exact. The file carries the pullback square cut out by an open of the target to ringed spaces and uses an upper cohomological bound for derived pushforward over a quasi-compact target (Tag 08D5, `isLE_rightDerived_obj_of_isQuasicoherent`), moved to the restriction by Tag 08FE (`isLE_rightDerived_pullback_obj`), together with quasi-coherence of the cohomology of `K` and its truncations. In a fixed degree a sufficiently low brutal truncation does not change either of the cohomology groups under comparison. The truncated complex is bounded below, so the bounded-below result for acyclic terms applies. The local cohomology isomorphisms imply the global comparison is invertible.

`schemeDerivedPushforward` and `schemeDerivedPushforwardUnit` also name the chosen derived pushforward and its unit in the standard derived-category models.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0G9N](https://stacks.math.columbia.edu/tag/0G9N) | `isIso_to_rightDerived_of_termwise_acyclic` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedAcyclic/Pushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 13 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.pullback_scheme_eq`, `AlgebraicGeometry.pushforwardToDerivedCategory_scheme_eq`, `AlgebraicGeometry.pushforwardToDerivedCategory_scheme_hasRightDerivedFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
