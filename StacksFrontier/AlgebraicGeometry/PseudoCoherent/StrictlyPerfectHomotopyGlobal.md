# Locally lifting maps out of finite free summands

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.StrictlyPerfectHomotopyGlobal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let p : G → F be an epimorphism of module sheaves on a ringed space, and let E be a direct summand of a finite free sheaf. Given a map E|_W → F|_W on an open W (restriction in the slice form `SheafOfModules.overFunctor`), `exists_local_lift_over_of_isDirectSummandOfFiniteFree` shows that each point of W has a smaller neighbourhood where the map lifts through the restriction of p (Tag 08C6).

For a finite direct sum of structure modules (`exists_local_lift_over_biproduct_unit`), lift each component section near the point, using local surjectivity of an epimorphism on sections (`exists_local_section_of_epi_mem`), and intersect the finitely many neighbourhoods. For a summand, use the given retract maps to pass from a lift for the sum to a lift for E. The file supplies the biproduct comparison used to assemble the componentwise lifts after restriction (`Functor.retractMapBiproduct_i_desc_of_hom`). The module docstring also announces Tag 08C7-related results on local null homotopies of complexes; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/StrictlyPerfectHomotopyGlobal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 5 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exists_local_factorization_over`, `AlgebraicGeometry.RingedSpace.exists_local_isNullHomotopyAt`, `AlgebraicGeometry.RingedSpace.isNullHomotopyAt_overRestrict`, `AlgebraicGeometry.RingedSpace.restrictComplexOver`, `CochainComplex.nonempty_homotopy_zero_of_isNullHomotopyAt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
