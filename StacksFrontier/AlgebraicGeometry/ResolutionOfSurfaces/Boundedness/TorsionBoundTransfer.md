# Transferring uniform bounds along divisibility

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.TorsionBoundTransfer`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a domain. If a divides cⁿ and the c-torsion in H¹(X, 𝒪_X) has length uniformly bounded by N across normal modifications of Spec A, the a-torsion has length uniformly bounded by nN (`exists_bound_length_torsionBy_firstCohomology_of_dvd_pow`). The bound on each module is `Module.length_torsionBy_le_of_dvd_pow`: the length of the a-torsion is at most n times that of the c-torsion when a divides cⁿ.

For a normal base domain and nonzero a and c, the same bound transfer applies to the cokernels of A → H⁰(Z, 𝒪_Z), where Z is the respective principal zero scheme (`exists_bound_length_quotient_baseToZeroSchemeSections_of_dvd_pow`). The proof uses the length identification of each such cokernel with the corresponding torsion submodule. The module docstring also lists an application to an element with reduced principal quotient, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/TorsionBoundTransfer.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_bound_length_torsionBy_firstCohomology_of_isReduced_quotient`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
