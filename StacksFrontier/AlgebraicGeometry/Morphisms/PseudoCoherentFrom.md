# Closed affine-space embeddings on compatible affine opens

Module `StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherentFrom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Restricting a locally finite-type morphism to compatible opens preserves local finite type (`locallyOfFiniteType_resLE`). For affine source and target, finitely many algebra generators of the source ring over the target give a surjection from a polynomial algebra, hence a closed immersion into relative affine space through which the morphism factors (`exists_isClosedImmersion_affineSpace`). Applying this to compatible affine opens U and V with U ⊆ f⁻¹(V) gives a closed immersion `U ⟶ 𝔸ⁿ_V` over V for an arbitrary locally finite-type morphism (`exists_isClosedImmersion_affineSpace_resLE`). The flatness of affine space over its base, listed in the module docstring, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/PseudoCoherentFrom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.flat_affineSpace`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
