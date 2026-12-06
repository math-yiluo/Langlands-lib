# The graded section of an admissible monomorphism’s cokernel

Module `StacksFrontier.Algebra.DifferentialGraded.Module.AdmissibleCokernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG A-modules over a commutative base and an admissible monomorphism f : K ⟶ L, choose a graded retraction π. `DifferentialGradedModule.Hom.cokernelGradedSection` sends the class of y in L/f(K) to y−f(πy). The expression vanishes on f(K), so it descends; it preserves degrees and the right action because f and π do. `Hom.cokernelπ_cokernelGradedSection` proves that it is a section of the projection.

`Hom.isAdmissibleShortExact_cokernelπ` combines the two graded splittings with injectivity of f and the defining exactness of the quotient. Thus `exists_isAdmissibleShortExact` extends every admissible monomorphism to such a sequence. The chosen section is a map of graded modules, not necessarily a chain map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/AdmissibleCokernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
