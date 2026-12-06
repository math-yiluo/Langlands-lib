# Ext duality on Cohen–Macaulay modules of fixed depth

Module `StacksFrontier.RingTheory.Dualizing.CohenMacaulayDuality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian local ring, ω a normalized dualizing complex over `A` (modules in universe `max u v`) and `d` a natural number. `IsCohenMacaulayModuleOfDepth A d` is the property of being a finite Cohen–Macaulay module of depth `d`, and `CohenMacaulayModulesOfDepth A d` the full subcategory of such modules. `cohenMacaulayExtDuality` is an equivalence from the opposite of this category (modules in universe `max u v`) to the same category with modules in universe `max (u+1) (v+1)`, where `Ext` lives. By `cohenMacaulayExtDuality_forget`, its functor followed by the inclusion is naturally isomorphic to `extIntoDualizingComplex ω d`, the functor M ↦ Ext⁻ᵈ(M, ω).

The derived dual of M is concentrated in degree −d. Taking that cohomology gives another finite Cohen–Macaulay module of depth d by biduality and the concentration criterion. The comparison with the single-degree model and its functoriality identify the double application with the identity, giving the equivalence.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B5A](https://stacks.math.columbia.edu/tag/0B5A) | `cohenMacaulayExtDuality` | cm_duality, that CM_d is anti-autoequivalent to itself |
| [0B5A](https://stacks.math.columbia.edu/tag/0B5A) | `cohenMacaulayExtDuality_forget` | cm_duality, that the anti-autoequivalence is M ↦ Ext^{-d}(M, ω) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/CohenMacaulayDuality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
