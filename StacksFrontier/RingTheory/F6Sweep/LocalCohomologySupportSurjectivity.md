# Detecting local-cohomology support by small localizations

Module `StacksFrontier.RingTheory.F6Sweep.LocalCohomologySupportSurjectivity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file restates, in the namespace `Stacks.LocalCohomology.SupportSurjectivity`, results of the namespace `Dualizing` on localization shrunk into the universe of the modules; each declaration is a one-line specialization. For a commutative ring `A`, a submonoid `S` with `Small.{v} S` and `M` in `ModuleCat.{v} A`:

- `smallLocalization S M` is `S⁻¹M` in `ModuleCat.{v} A`, and `smallLocalizationFunctor S` the corresponding endofunctor, which is additive and preserves finite limits and finite colimits (three lemmas).
- `smallLocalization_isZero_iff`: `S⁻¹M = 0` exactly when every element of `M` is killed by some element of `S`. `powers_small`: the powers of an element form a small submonoid.
- `derivedLocalization_isZero_iff`: the derived localization of `X` in `D(A)` vanishes exactly when the localization of every cohomology module of `X` does.
- `derivedPowerTorsion_iff_localizations`: for a finitely generated ideal `I` spanned by a finite set `s`, `X` has `I`-power-torsion cohomology exactly when its derived localization at the powers of each `f ∈ s` vanishes.

The module docstring announces the surjectivity of the change-of-support map on local cohomology (Tag 0DWV); that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/F6Sweep/LocalCohomologySupportSurjectivity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 55 declarations of the source file 9 are kept. The 46 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
