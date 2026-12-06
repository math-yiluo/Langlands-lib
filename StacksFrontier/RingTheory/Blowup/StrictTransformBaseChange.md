# Transport of power torsion under equivalences and scalar restriction

Module `StacksFrontier.RingTheory.Blowup.StrictTransformBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For r in a commutative ring R and an R-module X, `Submodule.mem_torsion'_powers_iff` says that x lies in the torsion submodule for the powers of r exactly when rⁿ • x = 0 for some n. `Submodule.map_torsion'_powers`: an R-linear equivalence X ≃ Y maps this torsion submodule of X onto that of Y. `Submodule.restrictScalars_torsion'_powers_algebraMap`: for an R-algebra B and a B-module X with compatible scalars, the B-torsion submodule for the powers of the image of r, with scalars restricted to R, is the R-torsion submodule for the powers of r.

The module docstring also announces an identification of the base change of a blowup chart modulo a-power torsion with the strict transform; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Blowup/StrictTransformBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `blowupBaseChangeCancelEquiv`, `blowupBaseChangeCancelEquiv_tmul_tmul`, `quotientTorsionEquiv`, `strictTransformEquivBaseChangeQuotientTorsion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
