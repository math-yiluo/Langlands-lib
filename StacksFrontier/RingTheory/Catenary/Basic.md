# Catenarity and passage to quotients and finite-type algebras

Module `StacksFrontier.RingTheory.Catenary.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Ring.IsCatenary` requires bounded lengths of strict prime chains between comparable endpoints and a common length for saturated chains. `Ring.IsUniversallyCatenary` applies the condition to every finite-type algebra in the base universe; Noetherianity is not included in this predicate. `Stacks.Catenary.SurjectiveImage.IsCatenaryAt` expresses the chain conditions at a pair in a preorder, and `IsCatenaryAt.of_image` pulls them back along an order embedding with order-connected image, which preserves saturation.

For a surjection `A → B`, `Ring.isCatenary_and_isUniversallyCatenary_of_surjective` transfers catenarity because the prime spectrum of B embeds onto the primes of A containing the kernel. That subset is order-connected. Universal catenarity transfers because a finite-type B-algebra is also finite type over A.

`isCatenary_of_homeomorph` transports topological catenarity by carrying irreducible closed chains and their refinements across a homeomorphism. For the `StacksIsUniversallyCatenary` predicate, `StacksIsUniversallyCatenary.isCatenarySpace` transfers the spectrum condition to finite-type algebras in arbitrary universes using a small equivalent algebra. `StacksIsUniversallyCatenary.trans` then gives stability under passage to a finite-type algebra by transitivity of finite type.

The module docstring also announces other formulations of catenarity, tests on quotients by minimal primes and on localizations, the dimension-function criterion and the essentially-finite-type result; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00NI](https://stacks.math.columbia.edu/tag/00NI) | `Ring.IsCatenary` |  |
| [00NK](https://stacks.math.columbia.edu/tag/00NK) | `Ring.isCatenary_and_isUniversallyCatenary_of_surjective` |  |
| [00NK](https://stacks.math.columbia.edu/tag/00NK) | `Ring.IsCatenary.of_surjective` |  |
| [00NK](https://stacks.math.columbia.edu/tag/00NK) | `Ring.IsUniversallyCatenary.of_surjective` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.1.4 | `Ring.IsCatenary` | catenary ring def |
| EGA | 0 16.1.4 | `Ring.isCatenary_and_isUniversallyCatenary_of_surjective` |  |
| EGA | IV 5.6.3 | `Ring.isCatenary_and_isUniversallyCatenary_of_surjective` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Catenary/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 85 declarations of the source file 16 are kept. The 69 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `IsUniversallyCatenary.isCatenarySpace` is `StacksIsUniversallyCatenary.isCatenarySpace` here; `IsUniversallyCatenary.trans` is `StacksIsUniversallyCatenary.trans` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 39 others belong to declarations left out.
