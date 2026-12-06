# Restricting an immersion to a closed immersion

Module `StacksFrontier.AlgebraicGeometry.Divisors.NormalCone.Functoriality.AffineChartMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemma `isClosedImmersion_resLE_of_le_coborderRange` concerns an immersion `i : Z → X` and an open `U` contained in the coborder of its image, the open complement of closure(range i) ∖ range i. It proves that the induced morphism from the inverse image of `U` to `U` is a closed immersion.

The restriction is a preimmersion. Its image is the restriction of the original image to `U`, and this set is closed in `U` because the original image is closed in its coborder. The affine charts, their covering and refinement properties and the chart-level map of conormal algebras, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/NormalCone/Functoriality/AffineChartMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 1 are kept. The 48 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
