# Affine retracts and finite projective associated sheaves

Module `StacksFrontier.Homology.PseudoCoherentRelative.TildeRetract`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Retract.isColimitCokernelCofork` and `Retract.cokernelIso`: in a preadditive category a retract X of Y, with `i ≫ r = 𝟙 X`, is the cokernel of `𝟙 Y - r ≫ i`. `Functor.FullyFaithful.retract`: a fully faithful functor reflects retracts. Hence `isQuasicoherent_of_retract`: on an affine scheme a retract of a quasi-coherent module is quasi-coherent, quasi-coherent modules there being closed under cokernels.

`exists_finiteProjective_tilde_of_retract` (affine case of Stacks 0BCI): if `H ≅ M^~` with M a finite projective R-module, a retract of `H` is N^~ for a finite projective R-module N. The retract is quasi-coherent, hence of the form N^~; full faithfulness of M ↦ M^~ descends the retract to a retract of N in M, and finiteness and projectivity of N follow from the splitting. `retractModules` and `exists_finiteProjective_tilde_of_retract_oxMod` restate this for retracts in the `StrictlyPerfect.OXMod` spelling of the category of `𝒪_{Spec R}`-modules. The module docstring also announces the version for a retract of the finite free sheaf `SheafOfModules.free` and that such a summand becomes finite free on a finite cover by standard opens; neither result is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherentRelative/TildeRetract.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AffineTilde.exists_finiteProjective_tilde_of_retract_free`, `Stacks.AffineTilde.exists_finite_span_free_away_of_retract_free`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
