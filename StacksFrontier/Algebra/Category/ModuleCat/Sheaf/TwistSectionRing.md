# Pure tensors of local sheaf sections

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TwistSectionRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring sheaf on a site with weak sheafification of abelian groups and locally bijective weak equivalences, `tensorSectionsAt` takes two sections at a site object, forms their pure tensor over the ring of sections there, and applies the sheafification unit. By `tensorSections_tensorMapAt` two sheaf maps act on this element by applying their section maps separately to the two factors; `tensorSections_tensorProductIsoAt` is the case of two isomorphisms.

The lemmas `tensorSections_leftUnitorAt` and `tensorSections_rightUnitorAt` show that a unit tensor with 1 is sent to the original section. The formulas `tensorSections_braidingAt` and `tensorSections_associatorAt` exchange and regroup the factors, respectively. They follow by applying naturality of the sheafification unit (`toSheafify_app_map_obj`) to the corresponding presheaf tensor formulas, together with the triangle identity `sheafifyCounit_toSheafify_app` for the unitors. No terminal object is needed for these local identities. The module docstring announces, for an invertible sheaf L, a graded commutative ring structure on ⨁ n : ℕ, Γ(L^⊗n) and a graded module structure on ⨁ j : ℤ, Γ(F ⊗ L^⊗j) over it; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TwistSectionRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 63 declarations of the source file 9 are kept. The 54 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
