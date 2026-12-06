# The relative Proj situation and its graded rings of local sections

Module `StacksFrontier.AlgebraicGeometry.Constructions.RelativeProjSectionRings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Situation` (Tag 01NN) is a scheme `S` with a `ℤ`-graded algebra `𝒜` over its sheaf of rings, in the library's sense of `SheafOfModules.GradedAlgebra`, whose homogeneous multiplication is commutative, whose negative pieces are zero and each of whose pieces is quasi-coherent; the pieces live in the universe of `S`. For an open `U ⊆ S`, `sectionPieces` gives `𝒜ₙ(U)` and `sectionRing` their direct sum over `n : ℕ`.

`SectionRingStructure` consists of a commutative graded-ring structure on these groups for every `U`, a ring map from `𝒪_S(U)` and ring maps restricting along inclusions of opens, with equations: products and unit are those of `𝒜` on homogeneous sections, the base map sends `r` to `r` times the unit in degree zero, and restriction acts summand by summand, is functorial and commutes with the base map. `sectionRingStructure_exists` builds one: multiplication and unit come from the algebra, restriction is extended from the summands by the universal property of the direct sum, and the laws are checked on summands. `sectionRingStructure` is chosen from this existence statement by `Classical.choice`, so its data are known only through these equations; no uniqueness is proved. `sectionRingGradedRing`, `sectionRingBaseMap` and `sectionRingRestrict` read off its fields, and `sectionRingGrading` with the instance `sectionRingGradingGradedRing` presents `sectionRing U` as internally graded by its summands. Relative `Proj` itself is not constructed here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NN](https://stacks.math.columbia.edu/tag/01NN) | `Situation` | the situation datum, on the SheafOfModules.GradedAlgebra substrate |
| [01NN](https://stacks.math.columbia.edu/tag/01NN) | `sectionRingStructure_exists` | graded rings of local sections |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 8.3.1 | `Situation` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/RelativeProjSectionRings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
