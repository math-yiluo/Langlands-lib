# Comparing derived sections with support to derived ideal torsion

Module `StacksFrontier.RingTheory.LocalCohomology.ModelComparison.DerivedTorsion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be a finitely generated ideal of a commutative ring `A`. `sectionsWithSupportIn_zeroLocus_eq_primaryComponent`: the sections of a module supported in `V(I)` are exactly its `I`-power-torsion elements, since `V(J) ⊆ V(I)` gives `I ⊆ √J` and hence `I^n ⊆ J`. `sectionsWithSupportInFunctorIsoPowerTorsionFunctor` makes this a natural isomorphism of functors on modules, and `derivedSectionsWithSupportInIsoDerivedPowerTorsion` passes it to the total right derived functors: `RΓ_{V(I)}` is isomorphic, as an endofunctor of `D(A)`, to the derived `I`-power-torsion functor followed by the inclusion of torsion modules. The isomorphism is the map out of the right derived functor induced by the transported derived unit; it is invertible because both units are invertible at K-injective complexes and every object is isomorphic to one (`isIso_app_of_iso_source` transfers invertibility along such an isomorphism).

`compareSectionsWithSupportLocalCohomology` composes this with the existing comparison `Dualizing.compareTorsionFunctors` to give the canonical natural transformation from `RΓ_{V(I)}` to local cohomology in the coreflection model, onto complexes with `I`-power-torsion cohomology (Stacks 0A6U). It is not an isomorphism in general (Stacks 0A6P), and its invertibility is not asserted in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/ModelComparison/DerivedTorsion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.derivedPowerTorsionProperty_derivedSectionsWithSupportIn`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
