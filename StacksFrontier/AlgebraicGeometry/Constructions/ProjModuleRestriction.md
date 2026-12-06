# Graded module restriction maps for standard opens of Proj

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjModuleRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be a nonnegatively graded commutative ring and `M` a compatibly integer-graded `S`-module. `GradedModuleDegreeZeroLocalization` defines `M₍f₎` inside `M_f` as the `S₍f₎`-span of fractions `x/f^r` with `x` of the same degree as `f^r`.

For positive-degree homogeneous `f ∈ S_d`, `g ∈ S_e` with `D₊(g) ⊆ D₊(f)`, `moduleRestrictionMaps` constructs `GradedModuleRestrictionMaps`, a compatible pair `M_f → M_g` and `M₍f₎ → M₍g₎` semilinear over the corresponding ring maps. A factorization `g^k = af` supplies invertibility of `f` on localization at `g`; the ordinary map extends the identity on `M`, and homogeneous fractions show it restricts in degree zero. The construction takes the internal decomposition of `M`.

`isLocalizedModule_degreeZeroMap` proves `M₍g₎` is the localization of `M₍f₎` at `g^d/f^e`. It checks the localized module conditions by expressing fractions over a power of this element and by clearing denominators in the ordinary localization. Scalars on the target are restricted along the corresponding degree-zero ring map. The uniqueness of the pair, announced by the module docstring, is not in the file.

References: Tag 01M4.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.2.7 | `GradedModuleDegreeZeroLocalization` | M_(f), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjModuleRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `GradedModuleRestrictionMaps.degreeZeroMap_unique`, `GradedModuleRestrictionMaps.localizedMap_unique`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
