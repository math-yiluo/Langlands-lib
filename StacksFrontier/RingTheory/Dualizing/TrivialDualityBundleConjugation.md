# Identifying the dg tensor factor with a change-of-rings tensor

Module `StacksFrontier.RingTheory.Dualizing.TrivialDualityBundleConjugation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : R →+* A` be a map of commutative rings in one universe, used through `f.toAlgebra`, and `M` a differential graded bimodule over `baseAlgebra R` and `DifferentialGradedAlgebra.degreeZero R A`.

- `Dualizing.quasiIso_eq_inverseImage_degreeZeroTotal`: the quasi-isomorphisms of complexes of `R`-modules are exactly the morphisms whose image under the total-direct-sum functor `degreeZeroTotalFunctor R R` has a quasi-isomorphism as complex of homogeneous components. Hence `Dualizing.degreeZeroTotalLocalizerMorphism R` is a morphism of localizers whose functor is an equivalence (`Dualizing.degreeZeroTotalFunctor_isEquivalence`), induced and a localized equivalence (instances).
- `Dualizing.derivedTensorBimoduleFunctorIsoCanonical`: `Dualizing.derivedTensorBimoduleFunctor M : D(R) ⥤ D(A)` is isomorphic to the derived change-of-rings tensor product `(canonicalDerivedTensorChangeOfRings f (degreeZeroComplex M.rightModule)).F` of Tag 06Y6 with the complex of homogeneous components of `M`; `Dualizing.nonempty_derivedTensorBimoduleFunctor_iso_canonical` is the same as a proposition.

Proof: both functors are left derived functors of one functor on complexes of `R`-modules along `DerivedCategory.Q`. The derived tensor product of Tag 09LS is transported along the localizer morphism above (`LocalizerMorphism.isLeftDerivedFunctor_iff_precomp`), the functors being derived are matched by `DifferentialGraded.absExtTensorRightTotalNatIso` and `Dualizing.baseAbsBalanceNatIso`, and uniqueness of right Kan extensions gives the isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/TrivialDualityBundleConjugation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
