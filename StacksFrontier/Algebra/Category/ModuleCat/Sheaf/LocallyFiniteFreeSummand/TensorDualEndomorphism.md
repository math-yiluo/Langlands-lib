# Internal Hom and restriction of sections on a ringed space

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFiniteFreeSummand.TensorDualEndomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For module sheaves F and G on a ringed space X (`RingedSpace.{u, u}`, modules in `u`), `Stacks.SheafOfModules.OnSpace.sheafHom` takes the internal-Hom presheaf of [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM) on the open-set site, whose sections over an open U are morphisms between the restrictions to the slice over U. It is a sheaf because the target G is a sheaf.

For an object V → U of the slice over an open U, `OnSpace.resSection` restricts a section of F over U to V along the restriction map of F. The module docstring announces the rank-one tensor-to-endomorphism morphism and its isomorphism criterion ([Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)); neither is defined or proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyFiniteFreeSummand/TensorDualEndomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 2 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
