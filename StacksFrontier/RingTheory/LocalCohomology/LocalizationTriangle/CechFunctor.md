# Module maps on alternating Čech terms

Module `StacksFrontier.RingTheory.LocalCohomology.LocalizationTriangle.CechFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Fin r → R` be elements of a commutative ring `R` and `g : M ⟶ N` a map of `R`-modules, in a module universe independent of that of `R`. `cechModMap f g s` is the induced map `M_{∏ i ∈ s, f i} → N_{∏ i ∈ s, f i}` on localizations; it sends `m/1` to `g m / 1` (`cechModMap_comp_mk`, `cechModMap_mkLinearMap`). The induced maps commute with the transition maps of the Čech complex (`cechι_comp_cechModMap`, `cechι_cechModMap`), since both composites are determined on the image of `M`. `cechTermMap f g p` is the induced map on the degree-`p` term, acting on each summand (`cechTermMap_lof`), and `cechTermMap_comp_cechD` proves that these maps commute with the alternating differential. The module docstring also announces the Čech complex as a functor of the module, into cochain complexes and into the derived category; these functors are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/LocalizationTriangle/CechFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 8 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
