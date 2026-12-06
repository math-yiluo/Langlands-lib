# Global sections written as maps from the monoidal unit

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjTripleVeroneseRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme module M, global sections of its iterated tensor powers can be read as morphisms from the monoidal unit. `Stacks.AlgebraicGeometry.ProjVeroneseRestrict.mulSections_eq_globalSection` identifies multiplication of two such sections with graded multiplication of the corresponding morphisms. It uses the section/morphism comparison in each degree. `secOf_app` says that applying a morphism between two tensor powers to a global section corresponds to postcomposing the unit map with that morphism. Neither formula requires invertibility of the original modules.

The module docstring describes the Veronese restriction of a graded map `A^(d) ⟶ Γ_*(Y, L)`, its comparison isomorphism and its generation condition; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleVeroneseRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 2 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
