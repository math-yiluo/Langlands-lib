# Dualizing modules over a Noetherian domain are torsion-free

Module `StacksFrontier.AlgebraicGeometry.Duality.DualizingModuleTorsionFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `Dualizing.isTorsionFree_of_isDualizingComplex_single` shows that a module over a Noetherian domain is torsion-free if the complex with that module in one degree is dualizing, the derived category being read at the local instance `HasDerivedCategory.standard`. Shifting reduces to degree zero, which is `Dualizing.isTorsionFree_of_isDualizingComplex_singleZero`; `Stacks.Duality.IsDualizingRingModule.isTorsionFree` restates the result for a dualizing module in the sense of Remark 0B4R.

If a nonzero scalar kills a nonzero element, that scalar lies in an associated prime of the module. Localizing at this prime gives a dualizing module for which the maximal ideal is associated. The associated-prime criterion for a dualizing module then says the maximal ideal is associated to the local ring itself. This local ring is a domain, so that associated prime must be zero. But the given nonzero scalar still lies in it, contradicting injectivity of localization. The module docstring also lists a stalkwise statement for dualizing modules on a locally Noetherian scheme, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DualizingModuleTorsionFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Duality.IsDualizingModule.isTorsionFree_stalk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
