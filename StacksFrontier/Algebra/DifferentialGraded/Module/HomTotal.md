# Total complex of homogeneous maps

Module `StacksFrontier.Algebra.DifferentialGraded.Module.HomTotal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG modules L, M over a DG algebra A over a commutative ring R, `DifferentialGradedModule.HomTotal` is the graded R-module ⨁ₙ Homⁿ_A(L, M) of homogeneous right A-linear maps. The differential `homTotalDifferential` on its n-th summand is f ↦ d_M f − (−1)ⁿ f d_L, viewed in the (n+1)-st summand (`homTotalDifferential_of`). The degree assertion `homTotalDifferential_mem` and the square-zero identity `homTotalDifferential_comp_self` follow summandwise from the Hom differential.

`homogeneousMapCongr` transports between equal degrees, leaving the underlying map unchanged. The same is true of `homogeneousMapShiftEquiv`, which identifies degree-n maps into M[k] with degree-(n+k) maps into M. Under these identifications the shifted target differential on the Hom complex has the extra factor (−1)ᵏ (`homogeneousMapShiftEquiv_differential`), since d_{M[k]} = (−1)ᵏ d_M and the exponents in the two commutators differ by k. The construction uses only the R-module structure on the total Hom; it does not supply a DG algebra action. `HomTotal` is declared in `Type u`, the universe of R, so L and M have carriers in that universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/HomTotal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.homogeneousMapCongr_heq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
