# Preservation and reflection of generic points of components

Module `StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.GenericPoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For T₀ quasi-sober spaces, `genericPoints_image_of_generalizingMap` carries generic points of irreducible components to generic points of components under a generalizing map. Conversely `mem_genericPoints_of_mem_genericPoints_image` reflects that property through an injective continuous map: any specialization to the given point maps to a specialization to its image, which must be trivial, and injectivity gives equality of the original points. The module docstring also announces that finiteness of the set of irreducible components passes to the source of an open embedding; the file does not contain this.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/LocalProperties/GenericPoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Set.Finite.irreducibleComponents_of_isOpenEmbedding`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
