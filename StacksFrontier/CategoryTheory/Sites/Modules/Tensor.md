# Underlying ring map and objectwise monoidal structure

Module `StacksFrontier.CategoryTheory.Sites.Modules.Tensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`associatedRingMap`: a map `a : O ⟶ Osharp.obj` from a presheaf of commutative rings to the underlying presheaf of a sheaf of commutative rings `Osharp` (valued in `CommRingCat.{w}`) induces, by forgetting commutativity, a map of presheaves of rings. `monoidalCategoryAssociatedRing` is the instance giving presheaves of modules over the underlying presheaf of rings of `Osharp` the monoidal structure of the objectwise tensor product, which exists because the rings are commutative.

The module docstring announces the tensor product of sheaves of modules, its compatibility with sheafification and the descent constructions behind it; none of these is declared in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/Tensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 2 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
