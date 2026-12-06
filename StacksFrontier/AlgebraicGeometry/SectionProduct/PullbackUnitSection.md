# The monoidal unit after pullback of scheme modules

Module `StacksFrontier.AlgebraicGeometry.SectionProduct.PullbackUnitSection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `j : Y' ⟶ Y`, `Stacks.PullbackUnitSection.unitRingedIso` identifies the pullback of the free rank-one module sheaf on `Y` with that on `Y'` (`(Scheme.Modules.pullback j).obj (unitModule Y) ≅ unitModule Y'`). `unitPullbackIso` then gives `j^*(𝟙_ Y.Modules) ≅ 𝟙_ Y'.Modules` for the monoidal units of scheme modules by comparing each monoidal unit with its free rank-one module sheaf. `unitPullbackHom` is the forward map `j^*(𝟙_ Y.Modules) ⟶ 𝟙_ Y'.Modules`, not its inverse.

The module docstring also announces the inverse comparison and the identification of the two pullbacks of a global section; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 8.5.1 | `unitRingedIso` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionProduct/PullbackUnitSection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 3 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
