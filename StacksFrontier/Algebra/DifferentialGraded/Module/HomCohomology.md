# Explicit cohomology of DG modules and Hom complexes

Module `StacksFrontier.Algebra.DifferentialGraded.Module.HomCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a right DG module X over a DG algebra over a commutative ring R, `DifferentialGradedModule.gradedCocycles`, `gradedCoboundaries`, and `gradedCohomology` construct Zⁿ(X) = ker dⁿ, Bⁿ(X) = im dⁿ⁻¹ ⊆ Zⁿ(X), and Zⁿ(X)/Bⁿ(X) as R-modules. Explicit short-complex homology data identify this quotient with the homology of the underlying cochain complex (`gradedCohomologyIso`), sending cycle classes to their quotient classes (`homologyπ_gradedCohomologyIso_hom`).

For an R-linear DG category, `DGCategory.homCohomology` forms the analogous quotient in the Hom complex. Two degree-zero cocycles are homotopic exactly when their difference is a boundary (`DGCategory.homotopic_iff_sub_mem`); the quotient of this relation gives `DGCategory.homotopyClassEquiv`. For right DG modules over a DG algebra B this identifies Hom_{K(B)}(N, P) R-linearly with degree-zero Hom cohomology (`homotopyCategoryHomLinearEquiv`).

Given `HomModuleData` for the internal Hom, the homogeneous-map equivalences transport kernels and images because they intertwine differentials. This gives `HomModuleData.gradedCohomologyEquiv` in every degree and `gradedCohomologyZeroEquiv` from the explicit degree-zero quotient to the homotopy-category morphisms. The latter is an identification with morphisms in K(B), not D(B). The module docstring also names isomorphisms from the homology of the internal Hom as a cochain complex; they are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 V 1.1 | `homotopyClassEquiv` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/HomCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 43 declarations of the source file 35 are kept. The 8 left out are not needed by the results for which the extract is made: `DGCategory.homCohomologyMk`, `DGCategory.homotopyClassEquiv_mk`, `DifferentialGradedModule.HomModuleData.gradedCohomologyZeroHomotopyClassEquiv`, `DifferentialGradedModule.HomModuleData.homologyIso`, `DifferentialGradedModule.HomModuleData.homologyZeroIso`, `DifferentialGradedModule.gradedLeftHomologyData_π`, `DifferentialGradedModule.gradedSc_moduleCatToCycles`, `DifferentialGradedModule.mem_gradedCoboundaries`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
