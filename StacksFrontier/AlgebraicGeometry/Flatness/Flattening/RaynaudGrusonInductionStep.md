# The smaller-fibre-support step of the flattening induction

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.RaynaudGrusonInductionStep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The proposition `HasFlatteningCentre` asks for a finite-presentation centre avoiding the protected open so that the strict transform is relatively flat. The predicate `ModuleFlatteningCentreBelow` asserts this for data whose fibre supports have dimension strictly below a bound.

On an affine chart, `hasFlatteningCentre_of_freeMap` starts with a smooth morphism of relative dimension n with geometrically integral fibres, a finite free map that is invertible on an open surjecting onto the base, and the induction hypothesis below n. The section map is universally injective, so the cokernel sequence stays short exact after every base change. The cokernel remains finitely presented and flat over the protected open and has fibre supports of dimension below n because the map is invertible at each fibre's generic point. Flatten the cokernel by induction; the exact sequence of strict transforms then transfers flatness to the middle term.

The theorem `hasFlatteningCentre_of_fiberFree` starts instead from finite local freeness on a surjecting open of the smooth affine morphism. It chooses such free maps over affine neighbourhoods of the base and assembles the resulting centres. The lower-dimensional assertion is an input, not proved by this step alone.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/RaynaudGrusonInductionStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
