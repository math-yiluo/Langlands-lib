# The inverse tower of lower truncations

Module `StacksFrontier.Algebra.Homology.DerivedCategory.TruncationTower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object E of the derived category D(A) of an abelian category A, `truncGETower` is the inverse system ℕᵒᵖ ⥤ D(A) with n-th term the canonical lower truncation τ≥₋ₙE. The map from stage n+1 to stage n is the canonical comparison for −(n+1) ≤ −n. The tower is built with `Functor.ofOpSequence`, so its objects and successive maps hold by definition (`truncGETower_obj`, `truncGETower_map_homOfLE_succ`). This file defines the tower, not an identification of its inverse limit with E.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/TruncationTower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
