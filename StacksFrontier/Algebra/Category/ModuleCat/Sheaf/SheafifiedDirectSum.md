# Sheafification of direct sums and underlying modules of graded algebras

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafifiedDirectSum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with rings and modules in the same section universe, `Stacks.sheafifyDirectSumIso` identifies the sheafification of the sectionwise direct sum of a family of module sheaves with their coproduct, assuming that coproduct exists. The index type is in `Type` with decidable equality. The proof uses preservation of colimits by sheafification and the counit isomorphism on each summand (`sheafificationDirectSumComponentIso`).

For a family of module presheaves indexed by `ℤ`, `directSumNatToInt` includes the nonnegative-degree sum in the full sum. By `bijective_directSumNatToIntApp` it is bijective on sections over an object when all negative-degree summands there are zero. The coordinate formula gives injectivity, and induction on sums of homogeneous sections gives surjectivity. If the hypotheses hold on every object, the inclusion is locally injective and locally surjective (`isLocallyInjective_directSumNatToInt`, `isLocallySurjective_directSumNatToInt`). `Stacks.subsingleton_of_isZero` shows that a zero sheaf of modules has no nonzero sections.

For a graded algebra `A` on a family of module presheaves `P` over `R`, take a ring-sheaf map `σ : R ⟶ T` and a ring-presheaf map `β` from the ungraded realization of `A` to the underlying presheaf of `T`, compatible with structure maps. Multiplication by the image of a scalar equals its module action (`smul_eq_structureMap_mul`). Thus `Stacks.GradedAlgebra.directSumHom` is the induced module-presheaf map from the sectionwise sum of `P` into the underlying module of `T` with scalars restricted by `σ`. If `β` is locally bijective, so is this map. Then `directSumIsoUnderlyingModule` identifies the sheafification of the sum with that module sheaf over `R`.

The sheafification statements assume weak sheafification of abelian groups and that it inverts exactly the locally bijective maps. The general step is `sheafifyIsoOfLocallyBijective`: a map c : M₀ ⟶ M.val from a module presheaf to the underlying presheaf of a module sheaf that is locally injective and locally surjective induces an isomorphism from the sheafification of M₀ to M (`sheafifyHomOfPresheafHom`, `isIso_sheafifyHomOfPresheafHom`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafifiedDirectSum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
