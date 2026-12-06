# Sectionwise data for an internal Hom of module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomLeftExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X. The abbreviation `structureSheaf Rc` forgets commutativity, and the instance `moduleRestrictScalarsTarget` keeps the action of S on an S-module after restriction of scalars along R → S. For module sheaves F and G, `SheafHom Rc F G` consists of a module sheaf H and, for each open U, an additive equivalence H(U) ≃ Hom_{𝒪_U}(F|_U,G|_U). Its axioms identify restriction with restriction of local homomorphisms and scalar multiplication with the action of restricted scalars on G over all smaller opens.

For u : G → G₁ and given internal-Hom data, `SheafHom.IsPostcomp` says a proposed map between their underlying module sheaves acts on every open by postcomposition with u|_U. These are specifications on supplied sheaves and maps, not existence statements. The space, the rings and the modules all live in one universe. The module docstring announces left exactness in both variables ([Stacks Project, Tag 01CO](https://stacks.math.columbia.edu/tag/01CO)), which is not proved here.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.1 | `structureSheaf` |  |
| SGA | 4 IV 12.2 | `SheafHom` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHomLeftExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 10 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 6 others belong to declarations left out.
