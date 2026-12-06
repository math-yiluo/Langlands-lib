# When ordinary Hom computes derived Hom

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedHomLeftOrthogonal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a DG (A,B)-bimodule N over DG algebras over a commutative ring, all in one universe. Suppose Q : K(B) → D(B) is bijective on maps from [N] to every target. `DifferentialGradedModule.bijective_comp_right_of_bijective_q_map` shows that postcomposition with a morphism t of K(B) whose image in D(B) is invertible is then bijective on maps out of [N]. `homShiftCoyonedaIso` identifies the cohomology of the internal Hom in each shifted degree with maps in K(B) from [N] into the shifted target.

Consequently `isInvertedBy_homToDerivedCategory_of_bijective_q_map` shows that internal Hom out of N followed by localization inverts quasi-isomorphisms, recognised by degree-zero cohomology of all shifts. `DerivedHomData.isIso_comparison_of_bijective_q_map` (Tag 0BYW) shows that for every derived Hom datum the comparison from that functor to RHom(N,−) ∘ Q is invertible. The assumption concerns maps out of the fixed first argument, not resolutions of the second. The module docstring also lists the resulting isomorphism of functors and the case of a module with property (P); they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYW](https://stacks.math.columbia.edu/tag/0BYW) | `isIso_comparison_of_bijective_q_map` | the comparison under the Hom hypothesis |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedHomLeftOrthogonal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.DerivedHomData.comparisonNatIso`, `DifferentialGradedModule.DerivedHomData.isIso_comparison_of_propertyP`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
