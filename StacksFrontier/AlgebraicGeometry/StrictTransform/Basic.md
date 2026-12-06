# Strict transforms as quotients and scheme-theoretic images

Module `StacksFrontier.AlgebraicGeometry.StrictTransform.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S, a morphism b : S′ → S and an ideal sheaf E on S′, `Stacks.StrictTransform.exceptionalPreimage` is the preimage in X ×_S S′ (`baseChange`) of the support of E, with open complement `exceptionalComplement`. The strict transform `sheaf f b E F` of a module F is the pullback of F to the base change, quotiented by the sections supported on that preimage, with quotient map `π`. The construction applies to arbitrary b and E and specializes to blowing up with the exceptional ideal in Tag 080D.

Unconditionally, the quotient map becomes an isomorphism off the exceptional preimage (`isIso_restrictFunctor_map_π`), the quotient has no nonzero sections supported on it (`supportedSections_sheaf_eq_zero`), and the unit of restriction to the complement is a monomorphism on it (`mono_unit_app_sheaf`). `exists_iso` is the universal property: an epimorphism q out of the pulled-back module whose restriction to the complement is a monomorphism, and whose target has monomorphic unit for restriction there, is isomorphic to π compatibly. These come from the corresponding results for quotients by supported sections, in complement form (the `..._of_compl_eq` lemmas).

For the structure sheaf, the supported sections on affine opens determine `ideal`, and the strict transform `scheme` of X is the closed subscheme it cuts out. `ideal_eq_ker_ι`: the ideal is the kernel of the inclusion of the open complement, so the strict transform is the scheme-theoretic image of that open; this uses `mem_supportedSectionsSubmodule_unit_compl_iff_mem_ker`. `ideal_eq`: if that inclusion is quasi-compact, the ideal on each affine open is exactly the supported sections there. The instance `quasiCompact_exceptionalComplement_ι` gives this quasi-compactness by base change from that of the complement of the support of E in S′.

The module docstring also lists a retrocompactness criterion for that quasi-compactness, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080D](https://stacks.math.columbia.edu/tag/080D) | `sheaf` | strict transform of a module |
| [080D](https://stacks.math.columbia.edu/tag/080D) | `ideal` | ideal of the strict transform of a scheme |
| [080D](https://stacks.math.columbia.edu/tag/080D) | `scheme` | strict transform of a scheme |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 X 2.4 | `scheme` | more general |
| SGA | 7 X 2.4 | `ideal_eq_ker_ι` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StrictTransform/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 22 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.StrictTransform.quasiCompact_ι_of_isRetrocompact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
