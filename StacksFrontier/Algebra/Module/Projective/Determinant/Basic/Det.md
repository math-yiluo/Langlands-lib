# Determinant maps for finite projective modules of equal ranks

Module `StacksFrontier.Algebra.Module.Projective.Determinant.Basic.Det`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For finite projective modules M, N over a commutative ring with equal rank at each prime, `ProjectiveDeterminant.map_mem` proves that the exterior algebra map of any linear f : M → N sends the determinant submodule of M into that of N. Equal stalk ranks give identical clopen rank loci and hence identical associated idempotents; the exterior algebra map preserves degree. Restriction defines `ProjectiveDeterminant.map`. A linear equivalence supplies the rank hypothesis by `rankAtStalk_congr`, and the determinant maps for it and its inverse are inverse by functoriality of the exterior algebra. `mapEquiv` packages the resulting equivalence. Constant rank is not assumed. The module docstring also announces the determinant of an endomorphism and its properties, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Projective/Determinant/Basic/Det.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 6 are kept. The 10 left out are not needed by the results for which the extract is made: `ProjectiveDeterminant.det`, `ProjectiveDeterminant.det_comp`, `ProjectiveDeterminant.det_eq_linearMap_det_of_basis`, `ProjectiveDeterminant.det_one_add_comp_comm_of_basis`, `ProjectiveDeterminant.existsUnique_scalar`, `ProjectiveDeterminant.map_comp`, `ProjectiveDeterminant.map_eq_det_smul`, `ProjectiveDeterminant.map_id`, `ProjectiveDeterminant.rankIdempotent_eq_one_of_free`, `ProjectiveDeterminant.submodule_eq_exteriorPower_of_free`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
