# The inverse-image structure map of a scheme morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Affine.Over`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For g : T → S, `inverseImageStructureMap` is the map g⁻¹𝒪_S → 𝒪_T of sheaves of commutative rings on T. It is the transpose of the comorphism `g.c` : 𝒪_S → g_*𝒪_T under the inverse-image/direct-image adjunction for the underlying continuous map. No affineness is required.

The module docstring also announces the category of schemes affine over a base and base change on it; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Affine/Over.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.AffineOver`, `AlgebraicGeometry.IsAffineHomOver`, `AlgebraicGeometry.affineBaseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
