# Reducedness over a reduced scheme

Module `StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a smooth morphism `f : X → Y` of schemes with Y reduced, `AlgebraicGeometry.stacks_isReduced_of_smooth` proves that X is reduced (Stacks 033B for schemes, as its docstring says). The affine open cover of Y pulls back to an open cover of X; each piece is smooth over a reduced affine scheme, hence reduced by `isReduced_of_smooth_of_isAffine`, and reducedness is local on X. The theorem `stacks_isReduced_of_etale` is the case of an étale morphism.

The module docstring describes the reduced closed subspace of an algebraic space on a closed set of points, its uniqueness and the étale locality of reducedness; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/ReducedClosedSubspace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 2 are kept. The 47 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.isReduced_of_etale` is `AlgebraicGeometry.stacks_isReduced_of_etale` here; `AlgebraicGeometry.isReduced_of_smooth` is `AlgebraicGeometry.stacks_isReduced_of_smooth` here.
- 12 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
