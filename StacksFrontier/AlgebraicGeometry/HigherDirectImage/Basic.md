# Higher direct image in nonpositive degrees

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `f : X ⟶ S` and a module F on X, the higher direct images are `(Scheme.Modules.pushforward f).rightDerivedPlus p`, computed in bounded-below derived categories. `Stacks.AlgebraicGeometry.HigherDirectImage.isZero_higherDirectImage_of_neg` shows that they vanish for p < 0, so they are quasi-coherent there (`isQuasicoherent_higherDirectImage_of_neg`), with no hypothesis on f or F. A zero sheaf of modules is quasi-coherent (`isQuasicoherent_of_isZero`) by comparison with the free sheaf on the empty index type (`isZero_free_pempty`). Degree zero is ordinary direct image because direct image is a right adjoint and hence left exact (`higherDirectImageZeroIso`), so the zeroth higher direct image is quasi-coherent exactly when the ordinary direct image is (`isQuasicoherent_higherDirectImage_zero_iff`). Nothing is asserted in positive degrees. Quasi-coherence of the pushforward along a morphism of affine schemes, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImage/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_pushforward_specMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
