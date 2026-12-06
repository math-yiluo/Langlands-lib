# Base change around a commutative square

Module `StacksFrontier.AlgebraicGeometry.RestrictionComparison.OverSquare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `q ≫ u = v ≫ p` be a commutative square `V ⟶ U ⟶ S`, `V ⟶ L ⟶ S` in a category with pullbacks. In the namespace `CategoryTheory.Over`, `pullbackSquareIso w` is a natural isomorphism `Over.pullback u ⋙ Over.pullback q ≅ Over.pullback p ⋙ Over.pullback v`: pulling an object of `Over S` back along `u` then `q` agrees with pulling it back along `p` then `v`.

By the pasting law both iterated pullbacks are pullbacks of `X.hom` along the composite `q ≫ u` (`isPullback_pullback_snd_pullback` and its primed form), so uniqueness of pullbacks gives the objectwise isomorphism `pullbackSquareObjIso`. `pullbackSquareObjIso_hom_left_fst` and `pullbackSquareObjIso_hom_left_snd` say that it commutes with the projections to `X.left` and to `V`; these equations also give naturality. The square need only commute; it need not be cartesian.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RestrictionComparison/OverSquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
