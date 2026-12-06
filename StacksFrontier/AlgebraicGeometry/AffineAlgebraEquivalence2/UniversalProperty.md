# Morphisms over a base into a scheme affine over it

Module `StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.UniversalProperty`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X and Y over S with `Y.hom` affine, `overHomEquivAlgebraHom` identifies morphisms X ⟶ Y over S with morphisms `pushforwardAlgebra Y.hom ⟶ pushforwardAlgebra X.hom` of 𝒪_S-algebras. The forward map is `pushforwardAlgebraMap` (`overHomEquivAlgebraHom_apply`); the inverse is `overHomOfAlgebraHom`, which glues the morphisms obtained on the preimages of affine opens of S. Its induced algebra map is the given one by `pushforwardAlgebraMap_overHomOfAlgebraHom`, and `overHomOfAlgebraHom_pushforwardAlgebraMap` uses `eq_of_pushforwardAlgebraMap_eq` to recover the original morphism. X need not be affine over S.

The module docstring also announces a lemma for the inverse of the bijection; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/UniversalProperty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.overHomEquivAlgebraHom_symm_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
