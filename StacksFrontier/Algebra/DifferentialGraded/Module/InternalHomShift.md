# A comparison of shifted internal Hom presentations

Module `StacksFrontier.Algebra.DifferentialGraded.Module.InternalHomShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a differential graded B-module N with an A-B-bimodule structure, a differential graded B-module P and an integer k, the file compares the k-shift of any presentation `H` of the internal Hom Hom^•_B(N, P) (a `HomModuleData`) with any presentation `Hk` of Hom^•_B(N, P[k]). As for `HomModuleData`, the DG algebras A, B and the modules lie in the universe of the base ring. The comparison needs no scalar sign on the represented homogeneous maps. `DifferentialGradedModule.HomModuleData.IsShiftComparison` specifies it: an element of degree n + k of `H` and its image in degree n of `Hk` have homogeneous maps taking the same values at homogeneous elements of N.

`HomModuleData.shiftComparison k H Hk` is such an isomorphism (`isShiftComparison_shiftComparison`), and `shiftComparison_unique` shows that at most one homomorphism has the property. The construction `shiftComparisonOf` transports a shift comparison between one pair of presentations along the comparison isomorphisms `HomModuleData.compare` (`isShiftComparison_shiftComparisonOf`); it is applied to the comparison of Tag 0FQR given by `shiftHomModuleIso`. The proof of `shiftComparison_unique` uses extensionality on homogeneous inputs and then the direct sum decomposition. `DifferentialGradedModule.homPresentationShiftIso` specializes to the presentations `homModulePresentation` chosen for the internal Hom functor, with its property `homPresentationShiftIso_apply`; naturality in P is not proved in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
