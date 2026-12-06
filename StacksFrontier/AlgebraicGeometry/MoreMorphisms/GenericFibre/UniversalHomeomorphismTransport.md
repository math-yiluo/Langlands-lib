# Geometric irreducibility under universal homeomorphism of sources

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.UniversalHomeomorphismTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For u : A ⟶ B a universal homeomorphism and q : B ⟶ S, `geometricallyIrreducible_comp_iff_of_universalHomeomorphism` proves that u ≫ q is geometrically irreducible if and only if q is. Each field-valued base change of the source comparison is a homeomorphism on the underlying spaces and hence preserves irreducibility. `universalHomeomorphism_fiberMapOfSourceHom` obtains the same type of map on each fibre by base change, so `geometricallyIrreducible_fiber_comp_iff_of_universalHomeomorphism` gives the corresponding equivalence at an individual point of S. The module docstring also announces that a universal homeomorphism is universally open and geometrically irreducible; neither is proved in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/UniversalHomeomorphismTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.geometricallyIrreducible_of_universalHomeomorphism`, `AlgebraicGeometry.universallyOpen_of_universalHomeomorphism`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
