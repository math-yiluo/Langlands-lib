# Faithfully flat descent of countably generated projectives

Module `StacksFrontier.RingTheory.Flat.FaithfullyFlat.CountablyGeneratedProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a faithfully flat map `R → S` of commutative rings and an `R`-module `M`, `Module.countablyGenerated_and_projective_of_faithfullyFlat_baseChange` proves that `M` is countably generated and projective if the `S`-module `S ⊗[R] M` is countably generated and projective. The ring, the algebra and the module lie in unrelated universes.

`Stacks.Projective.CountablyGeneratedDescent.solution` first descends countable generation from the base change. Projectivity of `S ⊗[R] M` gives flatness and the Mittag–Leffler property over `S`, and both descend to `M`. With countable generation of `M`, they imply projectivity by the characterization of projective modules as flat Mittag–Leffler modules that are independent sums of countably generated submodules (Tag 059Z), taking the family to consist just of `M`. This is first done with `S` and `M` in a common universe containing a copy of `R`; universe lifts of `S` and `M` reduce the general case to it, and the lift is removed at the end.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05A6](https://stacks.math.columbia.edu/tag/05A6) | `countablyGenerated_and_projective_of_faithfullyFlat_baseChange` | Countable generation is `Module.CountablyGenerated`, the predicate introduced with 0GVD. The base change is written `S ⊗[R] M`, Mathlib's order, the source writing `M ⊗_R S`. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 11.8.1 | `projective_of_countablyGenerated_of_projective_tensorProduct_of_small` | (ii), special case |
| SGA | 3 VIB 11.8.2 | `projective_of_countablyGenerated_of_projective_tensorProduct_of_small` | special case |
| SGA | 3 VIB 11.9.1 | `projective_of_countablyGenerated_of_projective_tensorProduct_of_small` | special case |
| SGA | 3 VIB 11.8.1 | `projective_of_countablyGenerated_of_projective_tensorProduct` | (ii), special case |
| SGA | 3 VIB 11.8.2 | `projective_of_countablyGenerated_of_projective_tensorProduct` | special case |
| SGA | 3 VIB 11.9.1 | `projective_of_countablyGenerated_of_projective_tensorProduct` | special case |
| SGA | 3 VIB 11.8.2 | `countablyGenerated_and_projective_of_faithfullyFlat_baseChange` | countably generated case |
| SGA | 3 VIB 11.8.1 | `countablyGenerated_and_projective_of_faithfullyFlat_baseChange` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/FaithfullyFlat/CountablyGeneratedProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
