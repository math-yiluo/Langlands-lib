# Localization and additivity for an algebra in degree zero

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DegreeZeroDerivedStructure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be an algebra over a commutative ring R and A an R-algebra with `IsOppositeAlgebra R S A`. For any chosen derived category of left A-modules (a `HasDerivedCategory` instance), `DifferentialGradedModule.degreeZeroComponent_isLocalization` shows that taking homogeneous components of a right DG module over S in degree zero and then applying cochain localization is a localization at the inverse image of the cochain quasi-isomorphisms. This transports localization across the equivalence with cochain complexes.

`degreeZeroDerivedLifting` identifies the derived comparison functor as a lift. `degreeZeroDerivedComponentIso` identifies the image of a DG module with the class of its homogeneous cochain complex, naturally in the module. Uniqueness of localization gives the comparison; preservation of binary products gives `degreeZeroDerivedEquivalence_functor_additive`. The module docstring also announces R-linearity of the equivalence and its commutation with the shift; they are not in this file, which proves additivity only.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DegreeZeroDerivedStructure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.degreeZeroComponentFunctor_linear`, `DifferentialGradedModule.degreeZeroDerivedEquivalence_functor_commShift`, `DifferentialGradedModule.degreeZeroDerivedEquivalence_functor_linear`, `DifferentialGradedModule.op_algebraMap_smul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
