# The cochain complex underlying a right DG module

Module `StacksFrontier.Algebra.DifferentialGraded.Module.CochainComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring R and a right DG A-module M, `DifferentialGradedModule.gradedDifferential` restricts d to an R-linear map Mⁿ → Mⁿ⁺¹. The complex `toCochainComplex` has those homogeneous pieces as terms; d²=0 follows from the module axiom.

`Hom.gradedMap` restricts a module homomorphism degree by degree, even for source and target in different universes. For a common module universe these restrictions form `Hom.toCochainMap` by compatibility with d, and give the additive `forgetToCochainComplex` functor. Separately, `leibniz_apply` proves d(xa)=d(x)a+(−1)ⁿx d(a) for x homogeneous of degree n and a arbitrary, by decomposition of a into homogeneous pieces.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09JI](https://stacks.math.columbia.edu/tag/09JI) | `DifferentialGradedModule` | differential graded modules |
| [09JI](https://stacks.math.columbia.edu/tag/09JI) | `DifferentialGradedModule.Hom` | homomorphisms |
| [09JI](https://stacks.math.columbia.edu/tag/09JI) | `DifferentialGradedModule.instCategory` | the category |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/CochainComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
