# Proper maps between finite-stage image systems

Module `StacksFrontier.AlgebraicGeometry.Limits.ProperImageSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S = lim S_i` be a limit-Noetherian situation over a nonempty directed preorder, and `f : X → Y` a map over S with good diagrams for `X, Y` at the same stage. Assume a proper morphism between their finite-type models over that stage, whose composite with the map from X agrees with the map through f and the model of Y. `exists_morphismAt_isProper_of_isProper_model` gives a morphism between the systems of scheme-theoretic images at a common stage, inducing f, with proper map at every component.

Base-change the given model morphism along each transition from the common stage, then take the induced image morphisms. Naturality follows from the commutative squares for the model transitions and cancellation of the image inclusions. The proper-image-map theorem makes the induced image maps proper because the ambient maps are proper after base change. Properness of the map of models is an input, not a conclusion about descending an arbitrary proper f.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ProperImageSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
