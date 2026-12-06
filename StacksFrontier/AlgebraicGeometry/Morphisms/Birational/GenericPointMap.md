# Evaluating rational maps at generic points

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericPointMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`GenericPointMapContext` packages schemes X and Y over a base S, an enumeration of the finitely many irreducible components of X by `Fin n` (n = 0 allowed), and a chosen generic point of each. A rational map over the base (`RationalMapsOver`: its composite with Y ⟶ S is the rational map of X ⟶ S) determines local data at each chosen generic point x, a `GenericPointLocalMap`: a point y of Y with the same image in S and a local homomorphism 𝒪_{Y,y} → 𝒪_{X,x} commuting with the maps from the base stalk.

By `genericPoint_mem_dense_open`, any dense open contains the chosen generic points: finiteness gives a nonempty open in each component missing the other components. Two equivalent representatives of the rational map agree on a dense open, hence give the same data at each point. `GenericPointMap` is a map from rational maps over the base to these families together with its values on every representative over the base (the point, and the stalk map as a heterogeneous equality); `nonempty_genericPointMap` shows that one exists, by evaluating the chosen representative `representativeOver`, and `genericPointMapForRationalMaps` picks one. The file does not establish injectivity or surjectivity of this map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericPointMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
