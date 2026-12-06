# The low-degree exact sequence of affine local cohomology

Module `StacksFrontier.RingTheory.LocalCohomology.LowDegree.LocalizationData`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be a finitely generated ideal of a commutative ring `R` and `U = Spec R ∖ V(I)`. `nonempty_localizationTriangleData` shows that a `LocalizationTriangleData` exists: choose a finite generating family and take the Čech data of the small model (`cechLocalizationTriangleDataFree`). `lowDegreeExactSequence` then states that some such data `D` gives, for every module `M` and every isomorphism `e : F ≅ complementTilde R I M` of a sheaf of modules `F` on `U`, the exact sequence
`0 → H⁰_I(M) → M → Γ(U, F) → H¹_I(M) → 0`
with the maps `localCohomologyZeroToModule`, `restrictionToComplement D M F e` and `localizationBoundary D M F e`. Injectivity on the left comes from `localCohomologyZeroToModule_injective`; the other three statements are those proved for any `LocalizationTriangleData`. The module universe is independent of the ring universe. The module docstring also names a triangle data built from the large Čech complex; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.4.3 | `lowDegreeExactSequence` | (1.4.3.2), special case |
| SGA | 2 II Corollary4 | `lowDegreeExactSequence` |  |
| SGA | 4 V 6.5 | `lowDegreeExactSequence` | (6.5.3), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/LowDegree/LocalizationData.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.cechLocalizationTriangleData`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
