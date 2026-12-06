# Monoidality of derived-category model comparison

Module `StacksFrontier.Homology.DerivedCategory.Monoidal.ModelComparisonMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an abelian monoidal category `A`, `CategoryTheory.modelEquivFunctorMonoidal` makes the canonical comparison `(StacksDraft.DerivedModel.modelEquiv h₁ h₂).functor` between two models of `D(A)` strong monoidal for their K-flat derived tensor products. The hypotheses include additivity of tensor in each variable, preservation of the initial object, existence and compatibility of the graded tensor products used for totalization, a braiding on cochain complexes, and a quasi-isomorphism from a K-flat complex to every complex.

`modelEquivKFlatQIso` identifies `kFlatQ` at the first model followed by the comparison with `kFlatLift (𝟭 A)` followed by `kFlatQ` at the second, using `Localization.compUniqFunctor` for the two functors `Qh`. The identity functor of `A` preserves K-flatness (`kFlat_mapHomologicalComplex_id`), and the monoidal structure is `Functor.kFlatComputedMonoidal` for `𝟭 A` and this isomorphism. The two derived models may have different morphism universes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/Monoidal/ModelComparisonMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
