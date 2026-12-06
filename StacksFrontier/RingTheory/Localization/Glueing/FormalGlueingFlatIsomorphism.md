# Lifting a short exact sequence along a flat quotient isomorphism

Module `StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingFlatIsomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be flat and induce an isomorphism modulo a finitely generated ideal `I` of `R`. Given a short exact sequence of `S`-modules with end terms the extensions of `N` and `M`, where `M` is `I`-power torsion, `exists_shortExactSequence_lift_of_flat_baseChange` constructs a short exact sequence over `R` with end terms `N` and `M`. The map from its middle term to the given middle term commutes with the canonical maps at both ends.

The proof first handles quotients by powers of the ideal using relation cycles, then sums of these quotients, and finally descends from a quotient resolution of the torsion module. The middle term over R is taken, after shrinking, in the universe `max x w y` of N, M and the given middle term.

The module docstring also describes faithful flatness along V(I), the bijectivity of base change on I-power-torsion modules and the equivalence of torsion categories; of these the file holds none, and the last two are the imported `IPowerTorsion` results named in the table.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05EG](https://stacks.math.columbia.edu/tag/05EG) | `exists_shortExactSequence_lift_of_flat_baseChange` |  |
| [05E9](https://stacks.math.columbia.edu/tag/05E9) | `IPowerTorsion.baseChange_bijective_iff_quotientMap_bijective` | the base-change criterion on ideal-power torsion modules |
| [05EC](https://stacks.math.columbia.edu/tag/05EC) | `IPowerTorsion.baseChange_equiv_of_quotientMap_bijective` | the torsion-submodule isomorphism and the equivalence of subcategories |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingFlatIsomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 30 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
