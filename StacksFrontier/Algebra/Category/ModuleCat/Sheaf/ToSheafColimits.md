# Colimits of the underlying additive sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToSheafColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on (C,K). Suppose weak sheafification of additive groups exists, with weak equivalences the locally bijective maps. For each shape J with colimits in additive groups in the coefficient universe, `SheafOfModules.stacks_preservesColimitsOfShape_toSheaf` shows that the forgetful functor from R-module sheaves to additive sheaves preserves J-colimits.

Module sheafification followed by forgetting the scalar action agrees with sheafifying the underlying additive presheaf; this composite preserves the stated colimits. The property descends through the sheafification adjunction because its right adjoint is fully faithful.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToSheafColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `SheafOfModules.preservesColimitsOfShape_toSheaf` is `SheafOfModules.stacks_preservesColimitsOfShape_toSheaf` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
