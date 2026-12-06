# Finite-over-smooth structure with geometrically integral fibres

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.EtaleLocalStructure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume `Statement057J`, the spreading statement for a geometrically irreducible open in a fibre of a normal morphism. The theorem `exists_finite_over_smooth_geometricallyIntegral_of_statement057J` gives, for a morphism locally of finite type, the finite-over-smooth description of Tag 057K after elementary étale neighbourhoods at a point and its image. The smooth morphism has relative dimension the local fibre dimension, its fibres are geometrically integral, the distinguished finite fibre is a singleton, and the intermediate residue-field extension is purely transcendental; the finite morphism is of finite presentation when the original morphism is locally of finite presentation.

The proof begins with the finite-over-smooth structure of Tag 052E. The connected component of the chosen point in its fibre is geometrically connected, being connected with a purely transcendental residue field extension, and smoothness then gives geometric irreducibility (`geometricallyIrreducible_of_geometricallyConnected_of_smooth`); the supplied spreading statement yields the required refinements with geometrically integral fibres. This result is conditional on that input.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/EtaleLocalStructure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
