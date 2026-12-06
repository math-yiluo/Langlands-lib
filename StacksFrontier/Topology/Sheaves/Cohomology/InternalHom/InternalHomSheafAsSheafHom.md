# The internal Hom sheaf of a ringed space as a SheafHom datum

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.InternalHomSheafAsSheafHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), and F, G sheaves of 𝒪_X-modules. `internalHomSheafHom Rc F G` presents the internal Hom sheaf Hom_{𝒪_X}(F, G) of Tag 03EM, taken on the ringed site of opens (`RingedSite.internalHomSheaf`), as a term of the structure `SheafHom` of Tag 01CO: its sections over an open U are identified, as abelian groups, with the 𝒪_U-module maps F|_U → G|_U, compatibly with restriction and with the action of 𝒪_X. The identification of sections comes from the full faithfulness of the forgetful functor on modules over the slice; both compatibilities hold by `rfl`.

The definition is a special case of EGA 0 4.1.5. The module docstring also announces the identification of the stalk of Hom_{𝒪_X}(F, G) with Hom(F_x, G_x) for F of finite presentation; the file does not contain it.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.5 | `internalHomSheafHom` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/InternalHomSheafAsSheafHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.internalHomSheafHom_obj`, `Stacks.SheafOfModules.internalHomSheafHom_sectionsEquiv_app`, `Stacks.SheafOfModules.internalHomSheafStalkEquiv`, `Stacks.SheafOfModules.internalHomSheafStalkEquiv_germ`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
