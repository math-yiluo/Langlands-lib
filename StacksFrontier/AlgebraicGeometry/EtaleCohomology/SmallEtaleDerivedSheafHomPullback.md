# The ring sheaf of the Zariski ringed site

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleDerivedSheafHomPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme S, the simp lemma `AlgebraicGeometry.SmallEtale.zariskiRingedSite_ringSheaf` identifies the sheaf of rings of the Zariski ringed site of S (the opens of S with its structure sheaf) with `S.ringCatSheaf`. The two constructions agree by definition, and the proof is `rfl`.

The functor ε^* on derived categories and the left-hand side of Tag 08JP that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleDerivedSheafHomPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SmallEtale.derivedAssociatedModuleDerivedSheafHom`, `AlgebraicGeometry.SmallEtale.derivedAssociatedModuleDerivedSheafHom_eq`, `AlgebraicGeometry.SmallEtale.derivedAssociatedModuleFunctor`, `AlgebraicGeometry.SmallEtale.smallEtaleRingedSite_ringSheaf`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
