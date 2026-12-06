# Coproducts of complexes with quasi-coherent cohomology on affine schemes

Module `StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentAdjoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X = Spec R, `isQuasicoherent_sigmaObj` shows that a direct sum of quasi-coherent 𝒪_X-modules is quasi-coherent. Applying the derived-category coproduct lemma to the weak Serre property of quasi-coherent modules, `derivedQuasicoherent_isClosedUnderCoproducts` shows that the objects of D(𝒪_X) with quasi-coherent cohomology are closed under direct sums. The induced full subcategory D_QCoh(𝒪_X) then has these sums (`hasColimitsOfShape_discrete_quasiCoherentDerivedCategory`). The index type lies in the scheme universe, which is also the morphism universe of the locally small derived-category model set as a local instance here. This is the affine case of Tag 08DT.

The module docstring also announces the right adjoint of the derived direct image over an affine base and part (1) of Tag 08D5 for a morphism of affine schemes; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/QuasiCoherentAdjoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Duality.affineQuasiCoherentDerivedPushforward`, `Stacks.Duality.hasCoproducts_quasiCoherentDerivedCategory_of_isAffine`, `Stacks.Duality.isLeftAdjoint_affineQuasiCoherentDerivedPushforward`, `Stacks.Duality.isLeftAdjoint_quasiCoherentDerivedPushforward_of_affine`, `Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_affine`, `Stacks.Duality.isQuasicoherent_isClosedUnderCoproducts`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
