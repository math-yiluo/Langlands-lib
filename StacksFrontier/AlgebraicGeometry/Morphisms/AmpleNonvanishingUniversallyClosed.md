# Affine nonvanishing opens of ample sections

Module `StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be ample and invertible on X, and assume the canonical morphism `X → Spec Γ(X, 𝒪_X)` is universally closed. Then the nonvanishing open of any global section s of L is affine (`Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple`). The canonical map to Proj of the section ring is an isomorphism under the hypothesis. Via `oneIso`, the left unitor `L ^⊗ 1 ≅ L`, the section gives a degree-one homogeneous element, and its nonvanishing open is the preimage of the corresponding affine standard open. The argument uses the canonical morphism `X.toSpecΓ`, not a chosen map to an arbitrary affine base.

The module docstring also announces the relative statement for an ample line bundle relative to a universally closed morphism (Tag 0EKE); it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/AmpleNonvanishingUniversallyClosed.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AmpleNonvanishingUniversallyClosed.isAffineHom_nonvanishingOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
