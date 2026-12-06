# Stalks of a module sheaf with a free trivialization

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeRank`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a topological space X and an open U, `LocallyFreeRank.inclF` is the full and faithful inclusion of the opens of U into the opens of X. It preserves covers and is continuous. The definitions `restrictRing` and `restrictMod` restrict sheaves along this functor. The isomorphism `restrictModIsoOver` identifies the latter restriction with slice restriction under the equivalence of module sheaf categories. A `Trivialization` on U consists of an index type ι and an isomorphism of the restricted module sheaf with the free sheaf on ι.

Let O be a sheaf of commutative rings on X, F a sheaf of modules over O, and x ∈ U. Write k for the stalk of O at x and kU for the corresponding restricted ring stalk. The isomorphism `restrictStalkRingEquiv` identifies kU with k by cofinality of the neighbourhoods in U. The same neighbourhood comparison on modules gives `Trivialization.stalk_restrictMod_linearEquiv`, with the kU-action on Fₓ transported by this ring isomorphism. The maps `stalkLMap` and `stalkLEquivOfIso` express functoriality and linearity on stalks.

`Trivialization.stalk_free_linearEquiv` identifies the stalk of a free sheaf on ι with the finitely supported module ι →₀ kU. The proof passes through the presheaf coproduct, using that a locally injective and locally surjective map of abelian presheaves induces a bijection on stalks. It then identifies the stalk of that coproduct with a direct sum of unit stalks and replaces each unit stalk by kU.

`LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp` composes these equivalences with the given trivialization and transports coefficients to k, giving a k-linear equivalence Fₓ ≃ₗ[k] (ι →₀ k). Like the other `Trivialization.stalk_…` theorems, it asserts only that the equivalence exists (`Nonempty`). The index type need not be finite, and the stalk need not be nonzero for this assertion. All the objects and index types use the same universe. The comment at the head of the file states Tag 01C9, the local constancy of the rank; that theorem is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 III 1.9.2 | `instContinuous` |  |
| SGA | 4 III 2.7 | `instContinuous` | continuity of Φ |
| EGA | IV 21.13.3 | `restrictRing` |  |
| SGA | 4 IV 14.1 | `restrictRing` | partial |
| EGA | 0 3.1.5 | `restrictMod` |  |
| EGA | IV 21.13.3 | `restrictMod` |  |
| SGA | 4 IV 11.2.2 | `restrictMod` | special case |
| EGA | 0 3.1.6 | `stalkLMap` | special case |
| EGA | 0 4.4.3 | `stalkLMap` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyFreeRank.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 34 are kept. The 7 left out are not needed by the results for which the extract is made: `LocallyFreeRank.IsLocallyFree`, `LocallyFreeRank.StalksNontrivial`, `LocallyFreeRank.Trivialization.rank`, `LocallyFreeRank.Trivialization.rank_eq_of_mem`, `LocallyFreeRank.Trivialization.stalk_restrictRing_ringEquiv`, `LocallyFreeRank.exists_locallyConstant_rank`, `LocallyFreeRank.unitStalkLEquiv_germ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 9 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 13 others belong to declarations left out.
