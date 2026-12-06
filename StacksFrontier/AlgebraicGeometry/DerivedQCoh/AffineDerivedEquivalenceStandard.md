# The affine derived equivalence in standard derived-category models

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineDerivedEquivalenceStandard`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file uses the standard derived-category models for modules over `R` and module sheaves on `Spec R`. `derivedQuasicoherent` is the property of having quasi-coherent cohomology in every degree. Derived sheafification and derived global sections give an adjunction with the corresponding full subcategory (`derivedTildeQuasicoherentAdjunction`).

The adjunction unit is invertible by the unbounded affine comparison (`isIso_derivedTildeGlobalSectionsAdjunction_unit`), so derived sheafification is fully faithful (`derivedTildeCompιFullyFaithful` and the instances `derivedTilde_full`, `derivedTilde_faithful`). The right adjoint detects the zero object on the subcategory (`isZero_of_isZero_derivedGlobalSectionsQuasicoherent_obj`): the K-injective calculation and affine vanishing criterion show an object there is acyclic if its derived sections vanish. Combining these gives the equivalence `derivedTilde_isEquivalence`. Composing with the full inclusion of the subcategory yields `mapDerivedCategoryFullyFaithful` for the functor induced by sheafification into the full derived category of module sheaves. `exists_iso_mapDerivedCategory` identifies every object with quasi-coherent cohomology as isomorphic to one in its image. The equivalence for derived global sections, the counit statement, the converse of the last result and the Hom translation listed in the module docstring are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineDerivedEquivalenceStandard.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 10 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.StandardModel.derivedGlobalSectionsQuasicoherent_isEquivalence`, `AlgebraicGeometry.StandardModel.homEquiv`, `AlgebraicGeometry.StandardModel.isIso_derivedTildeGlobalSectionsAdjunction_counit_app`, `AlgebraicGeometry.StandardModel.isQuasicoherent_homology_iff_exists_iso_mapDerivedCategory`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
