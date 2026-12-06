# Graded direct image of powers of an invertible module

Module `StacksFrontier.AlgebraicGeometry.RelativeAmple.DirectImageAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For invertible L on X, `Stacks.RelativeAmple.laurentPowers` is its sheaf of Laurent powers with degrees in `ℤ`; it is commutative (`isCommutative_laurentPowers`). If `f : X → S` is quasi-compact and quasi-separated, the degreewise direct images are quasi-coherent (`isQuasicoherent_pushforward_laurentPowers`), by invertibility of each tensor power and preservation of quasi-coherence under such a direct image.

`directImageAlgebra` uses the nonnegative truncation of this graded direct image, with degree `d ≥ 0` equal to `f_* (L^(⊗d))`. `directImagePowerMap` represents the adjunction map from its pullback to the nonnegative powers: the degreewise adjoints are induced by the comparison from integer powers to iterated powers. Multiplicativity follows from the definition of local multiplication in the iterated powers by transport of that in the integer powers. The construction does not assume relative ampleness. The module docstring cites lemmas computing the pieces and the multiplication of `directImageAlgebra` by `rfl`, and names the morphism `relativeAmpleProjHom` of Tag 01O9 and the isomorphism of Tag 0C6J; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmple/DirectImageAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.RelativeAmple.directImageAlgebra_mul_app`, `Stacks.RelativeAmple.directImageAlgebra_piece`, `Stacks.RelativeAmple.directImagePowerMap_value`, `Stacks.RelativeAmple.laurentPowers_piece`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
