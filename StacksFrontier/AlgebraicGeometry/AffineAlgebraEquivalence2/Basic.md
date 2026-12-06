# Quasi-coherence of the pushed-forward structure algebra

Module `StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism f : X ⟶ S, `isQuasicoherent_pushforwardAlgebra` proves that the algebra sheaf f_* 𝒪_X of `pushforwardAlgebra` is quasi-coherent on S. It is `isQuasicoherent_restrictScalars_pushforwardRing` from `StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic`: the underlying module is the unit module over f_* 𝒪_X with scalars restricted along 𝒪_S ⟶ f_* 𝒪_X.

The module docstring also announces the resulting functor from schemes affine over S to quasi-coherent algebras; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.affineQuasicoherentPushforwardFunctor`, `Stacks.AffineAlgebraEquivalence.affineQuasicoherentPushforwardFunctorCompι`, `Stacks.AffineAlgebraEquivalence.ringSheaf_pushforwardAlgebra`, `Stacks.AffineAlgebraEquivalence.structureMap_pushforwardAlgebra`, `Stacks.AffineAlgebraEquivalence.underlyingModule_pushforwardAlgebra`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
