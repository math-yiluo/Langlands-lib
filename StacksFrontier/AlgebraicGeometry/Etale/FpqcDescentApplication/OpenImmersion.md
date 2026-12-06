# Universally injective étale morphisms are open immersions

Module `StacksFrontier.AlgebraicGeometry.Etale.FpqcDescentApplication.OpenImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X ⟶ Y of schemes that is étale and universally injective, the instance `AlgebraicGeometry.isOpenImmersion_of_etale_universallyInjective` makes f an open immersion. The diagonal of f is an open immersion because f is étale and surjective because f is universally injective, so it is an isomorphism and f is a monomorphism; Mathlib's `IsOpenImmersion.of_flat_of_mono` then gives the open immersion. Only this implication is proved.

The criterion at generic points for an étale separated morphism that the module docstring announces is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02LC](https://stacks.math.columbia.edu/tag/02LC) | `isOpenImmersion_of_etale_universallyInjective` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.9.1 | `isOpenImmersion_of_etale_universallyInjective` | c) => a) |
| SGA | 1 IX 1.4 | `isOpenImmersion_of_etale_universallyInjective` | étale+radicial ⇒ open |
| SGA | 1 I 5.1 | `isOpenImmersion_of_etale_universallyInjective` | sufficiency |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Etale/FpqcDescentApplication/OpenImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isOpenImmersion_of_etale_of_separated_of_genericPoints_injOn`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
