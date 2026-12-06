# Pullback of the universal property of a graded algebra

Module `StacksFrontier.AlgebraicGeometry.PullbackTensor.UniversalGradedAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map f of ringed spaces, `bilinear_app_eq_of_pullbackUnit` tests equality of bilinear maps on two pulled-back sheaves using local sections in the images of the pullback units. At a stalk, these images generate after extending scalars, and two representatives can be read on a common neighbourhood.

If a graded algebra A is universal for a condition on its degree-one generator, `isUniversal_pullbackGradedAlgebra` gives the corresponding property for f^*A when allowed targets transpose to allowed targets under pushforward and the new generator satisfies the new condition. Construct `pullbackAlgebraUnitalHom` by adjunction from the universal map into the pushforward algebra. Preservation of multiplication is tested on pullback-unit sections and uniqueness follows by transposing back. As commutation of generators survives both operations, `isSymmetricAlgebra_pullbackGradedAlgebra` specializes the result to symmetric algebras. The module docstring also announces the corresponding statement for tensor algebras, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackTensor/UniversalGradedAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 19 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RingedSpace.isLeftAdjoint_pullbackFunctor`, `Stacks.RingedSpace.isTensorAlgebra_pullbackGradedAlgebra`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
