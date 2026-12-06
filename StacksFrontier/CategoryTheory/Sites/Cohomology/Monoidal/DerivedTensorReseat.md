# A monoidal derived category with prescribed tensor and unit

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.DerivedTensorReseat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`canonicalUnitIso` identifies the unit of `derivedMonoidal R`, for a sheaf of commutative rings R on a small site, with the structure sheaf concentrated in degree zero. It is the unit comparison of K-flat localization, using that the unit of the complex tensor is the degree-zero structure sheaf.

`canonicalDerivedMonoidal` transports the monoidal coherence by `reseat` along that unit isomorphism and the tensor comparison `monoidalTensorCanonicalIso` with the canonical derived tensor product. This gives a monoidal structure on the same derived category whose tensor and unit are, by construction, the derived tensor product functor and the structure sheaf in degree zero, not just isomorphic to them; the file states no equation to this effect. The module docstring also announces a symmetric version, a comparison on K-flat complexes and these on-the-nose equalities, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedTensorReseat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.DerivedMonoidal.canonicalComparison`, `Stacks.SheafOfModules.DerivedMonoidal.canonicalComparison_hom`, `Stacks.SheafOfModules.DerivedMonoidal.canonicalComparison_naturality`, `Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric`, `Stacks.SheafOfModules.DerivedMonoidal.curriedTensor_canonicalDerivedMonoidal`, `Stacks.SheafOfModules.DerivedMonoidal.tensorUnit_canonicalDerivedMonoidal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
