# A uniform lower cohomological bound for twisted inverse image

Module `StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.BoundedBelow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X ⟶ Y between quasi-compact quasi-separated schemes, at the locally small derived-category models, `exists_isGE_twistedInverseImage_obj` provides a uniform integer N: the twisted inverse image f^× of any object of D_QCoh(𝒪_Y) in degrees at least c lies in degrees at least c − N. The proof takes N from the uniform upper bound for derived direct image and applies the general argument for a right adjoint of Rf_*, which uses the adjunction and orthogonality of the derived t-structure. This is the quantitative part of Tag 0A9I.

The module docstring also announces the bounded-below consequence and the statement of Tag 0A9I in the source's indexing; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/BoundedBelow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.isBoundedBelow_twistedInverseImage_obj`, `Stacks.Duality.isBoundedBelow_twistedInverseImage_obj_and_exists_bound`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
