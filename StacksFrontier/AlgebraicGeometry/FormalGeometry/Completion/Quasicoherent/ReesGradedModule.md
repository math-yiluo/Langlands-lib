# Rees multiples and ideal-power multiples

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.Quasicoherent.ReesGradedModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal sheaf data I on a scheme X, any module F and n ≥ 0, `Stacks.Blowup.reesMultiple_natCast_eq_idealPowerMultiple` identifies the degree-n Rees multiple with the subsheaf IⁿF. The generators of the Rees multiple restrict on affine opens to products of sections from the nth ideal power with sections of F; conversely each such product is a Rees generator by the affine description of the degree-n piece. If F is quasi-coherent, `Stacks.Blowup.reesMultiple_isQuasicoherent` gives quasi-coherence using that equality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/Quasicoherent/ReesGradedModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
