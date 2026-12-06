# Projectivity of flat finite type algebras with geometrically integral fibres

Module `StacksFrontier.RingTheory.Flat.ProjectiveOfIntegralFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a Noetherian ring and `S` a flat finite type `R`-algebra whose fibres `S ⊗[R] κ(p)` are geometrically integral over the residue fields κ(p). `Module.Flat.projective_of_finiteType_of_geometricallyIntegral_fibres` proves that `S` is projective as an `R`-module. It is the case `A = R` of `Module.Projective.baseChange_of_geometricallyIntegral`, which assumes that Spec S → Spec R is geometrically integral and proves that `A ⊗[R] S` is projective over `A` for every quotient ring `A` of `R`, by Noetherian induction on the kernel of `R → A`.

In the induction step, if `A` is not reduced, the result for `A` modulo its nilradical gives the claim. If `A` is reduced, `Module.Projective.of_forall_quotient_tensorProduct_of_isReduced` does the step: `Module.Free.exists_ne_zero_of_isReduced` supplies a nonzero `f` with `A_f ⊗[A] C` free over `A_f` (generic freeness, for a finite type algebra `C` over a reduced nonzero Noetherian `A`); the map from `A` to the product of `A_f` and the `f`-adic completion of `A` is faithfully flat, and projectivity descends from the two factors, the second by the projectivity criterion over a complete base.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05FS](https://stacks.math.columbia.edu/tag/05FS) | `Module.Flat.projective_of_finiteType_of_geometricallyIntegral_fibres` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.4.6 | `Module.Free.exists_ne_zero_of_isReduced` | Domain base with M = B |
| EGA | IV 6.9.2 | `Module.Free.exists_ne_zero_of_isReduced` | M = B |
| EGA | IV 8.9.4.1 | `Module.Free.exists_ne_zero_of_isReduced` | Case M = B |
| SGA | 1 IV 6.7 | `Module.Free.exists_ne_zero_of_isReduced` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/ProjectiveOfIntegralFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
