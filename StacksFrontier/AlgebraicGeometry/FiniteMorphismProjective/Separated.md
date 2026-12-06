# Closedness of an immersion with finite composite

Module `StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Separated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `i : X ⟶ P` an immersion and `p : P ⟶ S` separated, if `i ≫ p` is finite then `isClosedImmersion_of_isImmersion` shows that `i` is a closed immersion. Finiteness descends to `i` by cancellation of the separated morphism; an immersion is a monomorphism, and a finite monomorphism is a closed immersion. The variant `isClosedImmersion_of_isImmersion_of_eq` takes a finite morphism `f` together with the equality `i ≫ p = f`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteMorphismProjective/Separated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
