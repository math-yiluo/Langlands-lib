# Zero-dimensional fibres over base stalks of dimension at most one

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.CodimensionOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be locally of finite type. In `finite_residueField_of_quasiFiniteAt_specializes`, if ν specializes to η, f is quasi-finite at ν, and the local ring 𝒪_{Y,f(η)} is Noetherian of Krull dimension at most one, then κ(η) is finite over κ(f(η)) through the residue field map of f. On affine charts the specialization gives an inclusion of primes; after localizing, finiteness follows from the finiteness half of Krull–Akizuki, `IsLocalRing.finite_residueField_of_quasiFiniteAt`.

Under the same conditions on 𝒪_{Y,f(x)}, `topologicalKrullDimAt_fiber_eq_zero_of_ringKrullDim_stalk_le_one` assumes that the local fibre dimension is zero at the generic point of every irreducible component of X containing x, and concludes that the fibre X_{f(x)} has local topological dimension zero at x. Each generic point of a component of the fibre through x has a quasi-finite generization in X, hence a finite residue field extension, and is therefore closed in the fibre; so these components are single points. The reverse inequality follows from semicontinuity of fibre dimension along a specialization to x from a quasi-finite point.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/CodimensionOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
