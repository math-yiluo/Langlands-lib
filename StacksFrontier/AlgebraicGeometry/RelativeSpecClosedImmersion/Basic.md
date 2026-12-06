# Closed immersions induced by locally surjective algebra maps

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecClosedImmersion.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A → B be a map of quasi-coherent algebra sheaves over a scheme S that is locally surjective on the underlying sheaves. Then `isClosedImmersion_relativeSpecMapOfAlgebraHom` shows that the induced map from the relative spectrum of B to that of A is a closed immersion.

On inverse images of affine base opens the two relative spectra are affine, and their maps on sections correspond to the original algebra map on that open. Local surjectivity of a quasi-coherent algebra map gives surjectivity there. Thus the restricted scheme maps are closed immersions, and the property is local on the target.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecClosedImmersion/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
