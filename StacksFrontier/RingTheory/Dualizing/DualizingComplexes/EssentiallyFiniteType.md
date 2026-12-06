# Dualizing complexes over essentially finite-type algebras

Module `StacksFrontier.RingTheory.Dualizing.DualizingComplexes.EssentiallyFiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `Dualizing.isNoetherianRing_of_isEssentiallyOfFiniteType`: an `A`-algebra `B` essentially of finite type over a Noetherian ring `A` is Noetherian.
- `Dualizing.exists_isDualizingComplex_of_isEssentiallyOfFiniteType` (Tag 0A7K): if moreover `K` is a dualizing complex over `A`, then `B` is Noetherian and has a dualizing complex `L`. Noetherianity of `B` is part of the conclusion, since `IsDualizingComplex` is stated only over a Noetherian ring.

The proof writes `B` as a localization of a finite type `A`-algebra `T`, chooses a surjection from a polynomial ring onto `T`, takes the upper shriek of `K` along this presentation (a dualizing complex over `T`, Tag 0BZL), and localizes it (Tag 0A7G). The derived categories are taken at the standard model.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7K](https://stacks.math.columbia.edu/tag/0A7K) | `exists_isDualizingComplex_of_isEssentiallyOfFiniteType` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DualizingComplexes/EssentiallyFiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
