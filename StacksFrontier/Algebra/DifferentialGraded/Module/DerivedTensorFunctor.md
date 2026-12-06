# Construction of the derived tensor functor

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A and B be differential graded algebras over a commutative ring, with ring, algebras and modules in one universe, and N a differential graded (A, B)-bimodule. Every differential graded A-module receives a quasi-isomorphism from a module with property (P), hence from a module whose class in the homotopy category K(A) is left orthogonal to the acyclics; this is `DifferentialGradedModule.exists_quasiIso_leftOrthogonal_acyclic`. With it as the resolution hypothesis of `tensorFunctorToDerivedCategory_hasLeftDerivedFunctor_of_resolutions`, `DifferentialGraded.Bimodule.tensorFunctorToDerivedCategory_hasLeftDerivedFunctor` shows that ordinary tensoring with N followed by localization of K(B) has a total left derived functor with respect to the quasi-isomorphisms of K(A), in the Kan-extension sense.

`derivedTensorFunctor N` : D(A) ⥤ D(B) is this derived functor. Its counit `derivedTensorFunctorCounit N` is a natural transformation from its composite with the localization functor of K(A) to ordinary tensoring followed by localization of the target. The instance `derivedTensorFunctor_isLeftDerivedFunctor` records its universal property. The module docstring also lists derivability at every object in the sense of Tag 05SV; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LS](https://stacks.math.columbia.edu/tag/09LS) | `tensorFunctorToDerivedCategory_hasLeftDerivedFunctor` | existence of the total left derived functor |
| [09LS](https://stacks.math.columbia.edu/tag/09LS) | `derivedTensorFunctor` | the derived tensor functor |
| [0BZ2](https://stacks.math.columbia.edu/tag/0BZ2) | `derivedTensorFunctorCounit` | the canonical map from the derived to the plain tensor product |
| [09LS](https://stacks.math.columbia.edu/tag/09LS) | `derivedTensorFunctor_isLeftDerivedFunctor` | universal property |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.tensorFunctorToDerivedCategory_isLeftDerivable`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
