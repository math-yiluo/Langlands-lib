# Products and restriction of projective modules

Module `StacksFrontier.RingTheory.Flat.ProjectiveOfIntegralFibresProd`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Module.Projective.prod` proves that the product of two projective modules is projective. `Module.Projective.trans` proves projectivity after restriction of scalars along a tower `A′ → A` in which `A` is a projective `A′`-module; only `A′` need be commutative. Combining them with the projectivity of each factor over `A × B`, `Module.Projective.of_prod_tensorProduct` proves that `(A × B) ⊗[R] M` is projective over `A × B` when `A ⊗[R] M` and `B ⊗[R] M` are projective over `A` and `B`.

`Module.faithfullyFlat_prod_of_forall_ne_top` shows that the product of two flat `R`-modules `A` and `B` is faithfully flat if, for each maximal ideal `m` of `R`, at least one of `mA ≠ A` and `mB ≠ B` holds.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.4.1 | `Module.faithfullyFlat_prod_of_forall_ne_top` | d), special case |
| EGA | 0 6.4.2 | `Module.faithfullyFlat_prod_of_forall_ne_top` | more general |
| SGA | 1 IV 2.1 | `Module.faithfullyFlat_prod_of_forall_ne_top` | (i), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/ProjectiveOfIntegralFibresProd.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
