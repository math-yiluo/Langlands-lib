# Scoped invertibility of pullbacks of invertible modules

Module `StacksFrontier.AlgebraicGeometry.AmpleLimit.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism `f : X ⟶ Y` of schemes and invertible module `M` on `Y`, `algebraicGeometryIsInvertible_pullback` supplies invertibility of the scheme-module pullback `f^*M`, both in the sense of the class `AlgebraicGeometry.SheafOfModules.IsInvertible`. It applies the ringed-space pullback result `Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback` to the underlying morphism and is an instance only in the `Stacks.AlgebraicGeometry.AmpleLimit` scope. This needs no affineness of `f`, no limit diagram and no ampleness of `M`.

The module docstring announces the descent of ampleness through cofiltered limits (Tag 09MT); it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleLimit/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
