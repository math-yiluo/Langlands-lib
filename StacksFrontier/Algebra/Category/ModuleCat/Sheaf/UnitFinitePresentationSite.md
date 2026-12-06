# The structure sheaf is of finite presentation

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site `(C, J)` with a sheaf of rings `R` whose sections lie in `Type t`, with the universes of objects, morphisms and sections independent, the file shows that `R`, as a module over itself, is of finite presentation in Mathlib's sense.

- `freePresentation I`: the tautological presentation of the free module `free I`: the standard basis generates it, and the empty family generates the kernel, which is zero; finite when `I` is finite.
- `unitPresentation`: the induced presentation of `unit R` through `free PUnit ≅ unit R` (`freePUnitIso`); it is finite.
- `unitOverPresentation Y`: the same for the restriction of `unit R` to the slice site over `Y`.
- `unitQuasicoherentData`: quasi-coherent data for `unit R` on the covering of the site by all its objects.
- `unit_isFinitePresentation`: an instance that `unit R` is of finite presentation.

Watch for: everything assumes `HasSheafify J AddCommGrpCat.{t}` and `J.WEqualsLocallyBijective AddCommGrpCat.{t}`; the global part also needs binary products in `C` and the same two hypotheses on every slice site `J.over Y`.

Reference: Tag 03DL.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UnitFinitePresentationSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
