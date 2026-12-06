# First-cohomology duality represented by the dualizing sheaf

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafClauseFive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme proper over a field `k` of dimension at most one, `clauseFiveAddEquiv` identifies maps from a quasi-coherent sheaf `F` to the canonical dualizing sheaf `ω_X` with the `k`-linear dual of `H¹(X, F)`, as additive groups; `clauseFiveAddEquiv_apply` gives its formula. `clauseFiveAddEquiv_naturality` proves naturality in `F`: precomposition of sheaf maps becomes precomposition of the cohomology functionals, through the square `clauseFiveNaturalitySquare` of the three identifications. `isQuasicoherent_dualizingSheafOverField` shows that `ω_X` is quasi-coherent, and `firstCohomologyDuality_dualizingSheafOverField` packages the equivalence and its naturality as a `FirstCohomologyDuality` in the curve situation.

`truncLEHomAddEquiv` says that maps from an object of `D^{≤n}` into the truncation `τ^{≤n}X` are the same as maps into `X`. If the dualizing complex has no cohomology below degree `−m`, its truncation `τ^{≤−m}` is its `−m`th cohomology sheaf placed in degree `−m`, and `singleShiftToDualizingComplex` is the resulting map to the complex (`singleShiftOneToDualizingComplex` at `m = 1`). A module placed in degree `−m` lies in `D^{≤−m}` (`isLE_singleShift`); `stepSingleShift` shows that placing both sheaves in degree `−m` preserves their Hom, and `stepTrunc` (with `stepTrunc_apply`) replaces the truncation by the whole complex. Degree-zero derived duality on the shifted source then identifies those maps with the dual of `H^m`; this chain is `dualityAddEquiv`, with formula `dualityAddEquiv_apply`, and `clauseFiveAddEquiv` is its case `m = 1`. Two private lemmas handle the naturality computation. No Cohen–Macaulay hypothesis is required for the additive comparison; it does not identify the whole dualizing complex with a shifted sheaf. The naturality of `dualityAddEquiv` in general degree, announced in the module docstring, is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BS2](https://stacks.math.columbia.edu/tag/0BS2) | `clauseFiveAddEquiv` | clause (5) |
| [0BS2](https://stacks.math.columbia.edu/tag/0BS2) | `clauseFiveAddEquiv_naturality` | clause (5): naturality |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingSheafClauseFive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 17 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Duality.clauseFiveStepSingle`, `Stacks.Duality.clauseFiveStepSingle_apply`, `Stacks.Duality.clauseFiveStepTrunc`, `Stacks.Duality.clauseFiveStepTrunc_apply`, `Stacks.Duality.dualityAddEquiv_naturality`, `Stacks.Duality.isLE_singleShiftOne`, `Stacks.Duality.stepSingleShift_apply`, `Stacks.Duality.truncLEHomAddEquiv_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
