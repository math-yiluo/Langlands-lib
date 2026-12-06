# A pseudo-coherent complex represents a pseudo-coherent derived object

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an m-pseudo-coherent cochain complex K of module sheaves on a ringed space, `IsPseudoCoherentComplexFrom.isPseudoCoherentFrom_Q` gives m-pseudo-coherence of its image in the derived category. The derived category is any one given by a `HasDerivedCategory` instance. The proof uses K itself and the identity isomorphism as the representative required by the definition. The module docstring also announces results on closed immersions of affine opens into affine spaces over the base; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isClosedImmersion_affineSpace_ι_comp`, `AlgebraicGeometry.exists_isClosedImmersion_affineSpace_ι_comp_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
