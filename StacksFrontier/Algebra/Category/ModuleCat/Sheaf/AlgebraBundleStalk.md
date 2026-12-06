# Sheafification of the underlying module presheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AlgebraBundleStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a sheaf of commutative rings on a site `(C,J)` and `G` a sheaf of modules over its underlying ring sheaf. The definition `SheafOfModules.valPresheaf` regards the underlying module presheaf of `G` as a module over the underlying presheaf of rings of `O` by restriction of scalars along the ring map induced by the identity of that presheaf.

`SheafOfModules.sheafifyValIso` identifies the module sheafification of this presheaf with `G`. The isomorphism is the counit of the sheafification adjunction evaluated at `G`. Rings, abelian groups and modules use the same section universe; the hypotheses are existence of sheaf composition along forgetting commutativity, weak sheafification for abelian groups, and `J.WEqualsLocallyBijective AddCommGrpCat`. The module docstring describes the tensor, exterior and symmetric algebras of an arbitrary sheaf of modules and their transport along isomorphisms; none of that is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/AlgebraBundleStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 2 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
