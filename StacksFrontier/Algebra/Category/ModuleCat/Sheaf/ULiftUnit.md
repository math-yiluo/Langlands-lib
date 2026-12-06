# Universe lift and local closure of module subsheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a sheaf of rings R on (C,J). `Stacks.SheafOfModules.moduleULiftFullyFaithful` proves full faithfulness of the sectionwise universe lift by taking the preimage of a map sectionwise under the fully faithful module lift; naturality descends by applying `ULift.down`. The lift is additive, and `evaluationAdditive` separately gives additivity of evaluation at each object.

For a module sheaf M and a submodule N of its underlying presheaf, `localClosurePresheaf` consists of the sections whose restrictions lie in N along some covering sieve. It is closed under addition by intersecting covering sieves; restriction and scalar multiplication preserve the condition. `localClosure` gives the corresponding submodule of the sheaf: the underlying presheaf of sets of M is a sheaf (`isSheaf_forgetPresheaf`), so the sheafified subfunctor of N is a subsheaf. The module docstring also describes maps out of the lifted unit object, kernels, image factorisations and exactness of the universe lift; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ULiftUnit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 66 declarations of the source file 6 are kept. The 60 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
