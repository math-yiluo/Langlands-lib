# Properness of the support of a module

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Proper.ProperSupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be locally of finite type and F a quasi-coherent `𝒪_X`-module of finite type. `isProperOver_supp_iff_isProper_schemeTheoreticSupport` shows that the support of F is proper over S (in the sense of `IsProperOver`) exactly when its scheme-theoretic support is proper over S. The two closed subscheme structures have the same underlying closed subset, so properness is independent of the chosen structure on that subset. This is the equivalence of conditions (1) and (2) of Tag 0CYS; the module docstring also announces the direct-image criterion, condition (3), which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CYS](https://stacks.math.columbia.edu/tag/0CYS) | `isProperOver_supp_iff_isProper_schemeTheoreticSupport` | conditions (1) and (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Proper/ProperSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isProper_schemeTheoreticSupport_iff_exists_pushforward`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
