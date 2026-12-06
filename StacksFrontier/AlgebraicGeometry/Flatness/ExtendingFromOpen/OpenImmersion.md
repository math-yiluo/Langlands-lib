# Open immersion from an isomorphism over a dense open

Module `StacksFrontier.AlgebraicGeometry.Flatness.ExtendingFromOpen.OpenImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isOpenImmersion_of_isIso_morphismRestrict` shows that a separated flat scheme morphism f : X → S locally of finite type is an open immersion if it is an isomorphism over a retrocompact scheme-theoretically dense open U ⊆ S.

The dense-open criterion gives local finite presentation. To prove monicity, use the diagonal X → X ×_S X, closed by separatedness. On the pullback over U the two projections coincide, so that pullback factors through the diagonal. Flatness preserves the scheme-theoretic dominance of the open on the self-product, forcing the diagonal ideal to vanish and the diagonal to be invertible. A flat monomorphism locally of finite presentation is an open immersion. The hypothesis is scheme-theoretic density and not merely topological density.

The stalkwise flatness statement for a flat morphism that the module docstring lists among the main results is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [081M](https://stacks.math.columbia.edu/tag/081M) | `isOpenImmersion_of_isIso_morphismRestrict` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.2.7 | `quasiCompact_ι_of_isRetrocompact` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/ExtendingFromOpen/OpenImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isFlatOver_unit_of_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
