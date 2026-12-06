# Descending generation from the algebraic closure

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingTwistGenerationGeneralField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the Cohen–Macaulay curve situation over an arbitrary field, assume coherence of the dualizing sheaf and an isomorphism between its pullback to the algebraic closure and the dualizing sheaf there. The theorem `isCoherent_dualizingSheafOverField_algebraicClosure` transfers coherence across this isomorphism: finite type is preserved by pullback, the new dualizing sheaf is quasi-coherent, and the new curve is locally Noetherian.

For a very ample invertible sheaf `L` of degree at least two, `nonempty_generatingSections_dualizing_tensorSheaf_of_isoAlgebraicClosure` applies the algebraically closed field result upstairs, where very ampleness and degree are preserved. It transports generation across the tensor pullback comparison and descends it to `ω_X ⊗ L` (Tag 0B5H over any field). Both the coherence of `ω_X` and the base-change isomorphism (part (2) of Tag 0E32 for `ω_X`) are hypotheses, so no Tag 0B5H attribute is attached.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingTwistGenerationGeneralField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
