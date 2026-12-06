# Natural comparison of tensor product constructions

Module `StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative rings on a site with the stipulated sheaf composition and weak sheafification data, `Stacks.TensorSheafSpellingIso.tensorSheafIsoMonoidal` gives an isomorphism from the tensor in the monoidal category of module sheaves to the sheafification of the sectionwise tensor of the underlying presheaves. Module and ring universes coincide. The monoidal structure is the library's `Stacks.SheafOfModules.monoidalCategory`, and the comparison is its shared isomorphism `Stacks.SheafOfModules.tensorObjIso`.

`tensorSheafIsoMonoidal_naturality` shows that the comparison intertwines the two tensor operations on maps. It applies naturality of the monoidal comparison and the formula for the native tensor bifunctor's map. `monoidalTensorIso` and `monoidalTensorIso_naturality` give the same statements for modules on a scheme, with the monoidal structure `Stacks.SheafInternalHom.schemeMonoidalCategory`. The module docstring's implementation notes also describe an explicit right-adjoint comparison and a sheafification instance that the file does not hold.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorSheafSpellingIso/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 4 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.TensorSheafSpellingIso.forgetRestrict`, `Stacks.TensorSheafSpellingIso.sheafifyMonoidal`, `Stacks.TensorSheafSpellingIso.structureSheafRing_eq_ringCatSheaf`, `Stacks.TensorSheafSpellingIso.tensorObjIsoOver`, `Stacks.TensorSheafSpellingIso.tensorObjIsoOver_naturality`, `Stacks.TensorSheafSpellingIso.valIso`, `Stacks.TensorSheafSpellingIso.valIso_inv_naturality`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
