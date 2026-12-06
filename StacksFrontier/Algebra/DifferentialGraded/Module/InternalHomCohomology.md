# Degree-zero cohomology of internal Hom

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B be DG algebras over a commutative ring R, with all algebras and modules in the universe of R. For a fixed differential graded right B-module N with compatible left A-action, degree-zero cohomology of Hom out of N identifies with homotopy classes of maps from N. The file makes this objectwise identification natural in the target. The class of a degree-zero cocycle is sent to the homotopy class of the differential graded module homomorphism with the same underlying map. Postcomposition commutes with that identification (`homOfCocycle_cocyclesEquiv_gradedCocyclesMap`), because the internal Hom functor acts by postcomposition (`homModuleFunctor_map_homogeneousEquiv`).

`DifferentialGradedModule.homCohomologyZeroFunctorIso` is the natural isomorphism on differential graded modules. After transporting along the descriptions of internal Hom and cohomology on the homotopy category (`homCohomologyZeroRestrictedIso`), `homCohomologyZeroNatIso` descends it through the homotopy quotient. The result is an isomorphism of functors to modules over the base, not a statement that degree-zero cohomology computes derived-category morphisms without further resolution. The module docstring also cites a lemma computing the identification on a representative cocycle; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LC](https://stacks.math.columbia.edu/tag/09LC) | `homCohomologyZeroNatIso` | degree-zero cohomology of the internal hom, functorially |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.cocyclesEquiv_val_val`, `DifferentialGradedModule.gradedCohomologyZeroEquiv_mk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
