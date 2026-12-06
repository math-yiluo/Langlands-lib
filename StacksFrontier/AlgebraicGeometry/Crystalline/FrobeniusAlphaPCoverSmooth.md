# Smooth morphisms have fixed relative dimension locally

Module `StacksFrontier.AlgebraicGeometry.Crystalline.FrobeniusAlphaPCoverSmooth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `f : X → Y` is smooth, then for every `x ∈ X` some open neighbourhood V of x has `V → Y` smooth of relative dimension n for some `n ∈ ℕ` (`AlgebraicGeometry.Smooth.exists_smoothOfRelativeDimension_nbhd`). Choose a standard smooth presentation on affine neighbourhoods of x and `f(x)`, take its presentation dimension, and compose with the open immersion of the target chart, of relative dimension zero. No characteristic or quasi-compactness assumption is needed, and no Frobenius degree formula is asserted.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Crystalline/FrobeniusAlphaPCoverSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Smooth.exists_bound_smoothOfRelativeDimension_nbhd`, `AlgebraicGeometry.exists_affine_relativeFrobenius_restriction_of_bound`, `AlgebraicGeometry.exists_affine_relativeFrobenius_restriction_of_smooth`, `AlgebraicGeometry.exists_iso_morphismRestrict_opensRange_of_isPullback`, `AlgebraicGeometry.hasConstantDegree_of_hasFiniteBasis_appTop`, `AlgebraicGeometry.isIteratedAlphaPCover_relativeFrobenius_localDegree`, `Crystalline.GlobalCrystallineSituation.relativeFrobeniusToTwist_isIteratedAlphaPCover_localDegree`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
