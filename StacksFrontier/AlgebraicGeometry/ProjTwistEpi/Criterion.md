# Epimorphisms and the pullback–pushforward adjunction

Module `StacksFrontier.AlgebraicGeometry.ProjTwistEpi.Criterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file gives a criterion for proving that a map out of a pulled-back sheaf of modules is an epimorphism by working with its adjoint transpose.

For a morphism of schemes f, `exists_preimage_opens_of_isInducing` shows that every source open is an inverse image when the source has the topology induced by f. Given this inverse-image property, `faithful_pushforward` proves that pushforward of module sheaves along f is faithful, since equality on inverse images detects equality on all source opens.

For any adjunction L ⊣ R with R faithful, `epi_homEquiv_symm_of_epi` shows that an epimorphism X ⟶ R(Y) has epimorphic transpose L(X) ⟶ Y. The unit formula writes the original map as a composite with the image of the transpose under R. Epimorphy passes to that second factor and is reflected by faithfulness.

The adjunction criterion runs from the pushforward form to the pullback form. The file cites Stacks Project Tag 01N0.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistEpi/Criterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
