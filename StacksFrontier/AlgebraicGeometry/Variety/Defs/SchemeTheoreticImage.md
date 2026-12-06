# The map to the scheme-theoretic image is dominant on sheaves

Module `StacksFrontier.AlgebraicGeometry.Variety.Defs.SchemeTheoreticImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact morphism of schemes f : X ⟶ Y, `AlgebraicGeometry.toImage_isSchemeTheoreticallyDominant` proves that the factorization `f.toImage` of f through its scheme-theoretic image is scheme-theoretically dominant: its kernel ideal sheaf is zero. The proof checks this on the cover of the image by the preimages of the affine opens of Y, where the map on sections induced by `f.toImage` is injective.

The module docstring also announces a product map over a common base and, over a field, an identification of the scheme-theoretic image of a product of two quasi-compact morphisms with the product of their images; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Defs/SchemeTheoreticImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.existsUnique_imageProductMapIso`, `AlgebraicGeometry.isSchemeTheoreticallyDominant_pullback_map_left`, `AlgebraicGeometry.isSchemeTheoreticallyDominant_pullback_map_right`, `AlgebraicGeometry.productMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
