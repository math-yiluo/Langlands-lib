# Negative and degree-zero local cohomology of a module

Module `StacksFrontier.RingTheory.LocalCohomology.AffineLocalizationTriangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative ring, I a finitely generated ideal and M an A-module. Local cohomology RΓ_{V(I)} is the library's coreflection of D(A) onto the objects with I-power-torsion cohomology (`Dualizing.localCohomologyFunctor`, with adjunction `Dualizing.localCohomologyAdjunction`). The derived category is `HasDerivedCategory.standard`. All results are in the namespace `Stacks.LocalCohomology`.

- `isZero_localCohomologyModule_of_neg`: H^i_{V(I)}(M) = 0 for i < 0.
- `mono_localCohomologyZeroToModule` and `localCohomologyZeroToModule_injective`: the canonical map H⁰_{V(I)}(M) → M is a monomorphism, hence injective.
- `eq_zero_of_comp_localCohomologyCounit_eq_zero`: a morphism from an object with I-power-torsion cohomology into RΓ_{V(I)}(K) that the counit kills is zero; it rests on `map_eq_zero_of_comp_counit_eq_zero`, the same statement for any additive left adjoint.
- `isIPowerTorsion_of_iso`, `isIPowerTorsion_of_isZero`, `isIPowerTorsion_of_injective`: I-power torsion passes along isomorphisms and to submodules, and holds for zero modules; `isZero_of_isIso_eq_zero`: an isomorphism equal to zero has zero target.

For negative degrees, a truncation in degrees ≤ −1 of a complex representing RΓ_{V(I)}(M) still has I-power-torsion cohomology and maps to it isomorphically on cohomology in those degrees; its composite with the counit to M (in degree 0) is zero for degree reasons, so the map is zero and the cohomology vanishes. For degree zero, the truncation in degrees ≤ 0 is a module B in degree 0; the counit gives a module map B → M, and the same universal property applied to its kernel shows that kernel is zero.

The module docstring also announces derived sections on the complement Spec A ∖ V(I), K-injective resolutions of complexes of sheaves on Spec A and the vanishing of negative cohomology of those derived sections; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/AffineLocalizationTriangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 10 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.derivedSectionsOnAffineComplement`, `Stacks.LocalCohomology.derivedSectionsOnAffineComplementUnit`, `Stacks.LocalCohomology.derivedSectionsOnAffineComplement_isRightDerivedFunctor`, `Stacks.LocalCohomology.exists_quasiIso_isKInjective_specModules`, `Stacks.LocalCohomology.hasPointwiseRightDerivedSectionsOnAffineComplement`, `Stacks.LocalCohomology.isZero_homology_complement_of_neg`, `Stacks.LocalCohomology.sectionsOnAffineComplement`, `Stacks.LocalCohomology.sectionsOnAffineComplement_additive`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
