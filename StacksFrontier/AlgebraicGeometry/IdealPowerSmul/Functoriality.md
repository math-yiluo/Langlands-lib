# Maps on ideal-power subsheaves

Module `StacksFrontier.AlgebraicGeometry.IdealPowerSmul.Functoriality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism g : A ⟶ F of quasi-coherent modules on X, a quasi-coherent sheaf of ideals J : `X.IdealSheafData`, and n ≥ 0, `idealPowSmulMap` restricts g to Jⁿ • A ⟶ Jⁿ • F. Its composite with the inclusion Jⁿ • F ⟶ F is the inclusion Jⁿ • A ⟶ A followed by g, by `idealPowSmulMap_comp_ι`. On each open a morphism of modules carries the I-multiples among the sections to I-multiples, by additivity and compatibility with scalar multiplication (`mem_smul_top_app`); naturality (`app_apply_map`) and affine-local membership then give the result on arbitrary opens. The resulting map uses `liftToSubmodule`, the sectionwise corestriction of a morphism whose values lie in a given submodule of the target, with `liftToSubmodule_comp_ι` as its factorisation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IdealPowerSmul/Functoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
