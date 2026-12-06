# Additivity and adjunction of extension of scalars

Module `StacksFrontier.RingTheory.Dualizing.UpperShriek.FlatBaseChangeHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism `g : R →+* S` of commutative rings in one universe `u`, `Dualizing.FlatHomology.E g` is extension of scalars `ModuleCat R ⥤ ModuleCat S`, on modules in universe `max v u`. Two instances record that it is a left adjoint and additive; both come from the extension–restriction adjunction `ModuleCat.extendRestrictScalarsAdj`.

The module docstring announces a cohomological criterion for morphisms out of a flat base change in `D(R)` and the results leading to it; none of these is in the file, which holds only the three declarations above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/UpperShriek/FlatBaseChangeHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 3 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
