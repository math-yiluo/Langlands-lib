# Finite affine open covers of quasi-compact schemes

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.LocalDescentRefine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_finite_affineOpen_cover`: a quasi-compact scheme `X : Scheme.{u}` (`[CompactSpace X]`) is covered by finitely many affine opens `V a`, indexed by a finite type `ι : Type u` in the scheme's own universe. The proof applies `AlgebraicGeometry.isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens` to the whole space, which is a finite union of affine opens, and indexes the cover by that finite set. No quasi-separatedness is assumed.

The module docstring announces descent of morphisms and of modules of finite presentation along a cofiltered limit of schemes; the file holds none of these results, and the variables `D` and `c` of its sections are unused.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/LocalDescentRefine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ModuleLimits.exists_canonical_eq_of_isLimit`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_common_stage_localDescent`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_common_stage_localDescent_cover`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_filteredColim`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_filteredColim'`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_map_of_pullback_upToIso_of_isLimit`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_map_of_pullback_upToIso_of_isLimit'`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_stage_localDescent_agree_on`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_stage_localDescent_cover_agree`, `Stacks.AlgebraicGeometry.ModuleLimits.valSections_stageTransport_agree`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
