# Scalar tower for localized modules

Module `StacksFrontier.RingTheory.Flat.UniversallyInjectiveLocalize`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be a ring map, `N` an `S`-module with a compatible `R`-module structure, `q` a prime of `S` and `p = q.under R`. The instance `Stacks.UniversalInjectivity.isScalarTower_atPrime_localizedModule` gives `IsScalarTower R R_p N_q`, where the `R_p`-action on `N_q` is the `S_q`-action restricted along `R_p → S_q` (`Stacks.UniversalInjectivity.LocalizationCriteria.moduleRpMq`). The proof rewrites the composite `R → R_p → S_q` as `R → S_q`.

The module docstring also announces flatness of localized modules over `R` and `R_p` and locality of `R_p → S_q`; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/UniversallyInjectiveLocalize.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.UniversalInjectivity.flat_localizedModule`, `Stacks.UniversalInjectivity.flat_localizedModule_atPrime`, `Stacks.UniversalInjectivity.flat_localizedModule_of_isLocalization`, `Stacks.UniversalInjectivity.isLocalHom_algebraMap_atPrime`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
