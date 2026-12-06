# Affine vanishing and cofinal affine refinements

Module `StacksFrontier.AlgebraicGeometry.Cohomology.TruncationTowerInput`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `F` on a scheme and an affine open `U`, `isZero_moduleCohomology_of_isAffineOpen` gives zero module-valued cohomology of sections over `U` in positive degrees. The affine vanishing theorem for abelian-group-valued cohomology is transported through the forgetful functor from modules to abelian groups: it is exact, commutes with right derived functors, and detects zero objects.

`affineZeroHypercover` covers any open by the affine opens contained in it. `affineCoverings` collects the covering families whose members are affine opens. For an arbitrary covering family, `affineRefinement` replaces each member with all affine opens inside it and `affineRefinementHom` gives the refinement morphism. The affine basis property makes the refined family a cover, proving `exists_mem_affineCoverings_nonempty_hom`, cofinality of affine coverings under refinement. These are the local inputs to a truncation-tower comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/TruncationTowerInput.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
