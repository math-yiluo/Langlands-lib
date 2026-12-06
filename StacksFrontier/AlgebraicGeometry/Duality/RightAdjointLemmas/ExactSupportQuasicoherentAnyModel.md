# Derived sheaf Hom with exact support at an arbitrary model

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.ExactSupportQuasicoherentAnyModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed quotient morphism of ringed spaces, `derivedSheafHomExactSupport` and `derivedSheafHomExactSupportComparison` provide the total right derived functor and its comparison with the functor on complexes for the supplied derived-category models. The comparison is invertible on K-injective complexes. For a quasi-isomorphism K → J with J K-injective, `derivedSheafHomExactSupportObjIso` computes the value at K by applying underived sheaf Hom with exact support to J termwise.

For a pseudo-coherent closed immersion of schemes, `exists_isZero_isQuasicoherent_homology_sheafHomExactSupport` proves at the level of complexes that this termwise output has quasi-coherent cohomology and vanishes in sufficiently low degrees if K has these properties. The proof interprets the complexes in the standard model to apply the bounded-below quasi-coherence result. The complex-level statement can then be read in any supplied model via the K-injective formula, giving `isBoundedBelow_isQuasicoherent_derivedSheafHomExactSupport_obj`.

The conclusion gives an existential lower bound and quasi-coherence degree by degree. It transports Tag 0A78(1), not the affine comparison of part (2).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportQuasicoherentAnyModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Duality.AnyModel.hasPointwiseRightDerivedFunctor_sheafHomExactSupport`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
