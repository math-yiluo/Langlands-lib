# The relative ampleness base-change condition

Module `StacksFrontier.AlgebraicGeometry.Quot.PolarizedFamiliesFibered`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.Scheme.Modules.RelativelyAmpleBaseChange` is the assertion that for any Cartesian square formed by `f : X → S`, `S′ → S`, `f′ : X′ → S′`, and `p : X′ → X`, a relatively ample `𝒪_X`-module L for f pulls back to a relatively ample module `p^*L` for f′. Both L and `p^*L` are assumed invertible. This is a predicate, not a proof of base-change stability. The module docstring announces that polarized families form a category fibred in groupoids, with fill-ins and lifts by base change; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Quot/PolarizedFamiliesFibered.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 1 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
