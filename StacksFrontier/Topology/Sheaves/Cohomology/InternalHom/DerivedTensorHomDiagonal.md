# The morphism K ⊗^L RSheafHom(M, L) → RSheafHom(M, K ⊗^L L) on a ringed site

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site with structure sheaf 𝒪 (`RingedSite.{u, u, u}`), with sheafification of abelian sheaves, `WEqualsLocallyBijective`, an additive tensor product of 𝒪-modules and total tensor complexes for all pairs of complexes; the derived category is the one of the local instance `HasDerivedCategory.standard`. For objects K, L, M of D(𝒪) the file constructs the canonical morphism of Tag 0BYS

`derivedTensorHomDiagonal X K L M` : K ⊗^L RSheafHom(M, L) → RSheafHom(M, K ⊗^L L).

## Main definitions and results

Let A = `kFlatModel X K` be the chosen K-flat representative of K, I and N the chosen K-injective representatives of L and M, and J the chosen K-injective resolution of Tot(A ⊗ I) with augmentation q. The complexes `derivedTensorHomTensorModel` = Tot(A ⊗ I), `derivedTensorHomSourceModel` = Tot(A ⊗ SheafHom(N, I)) and `derivedTensorHomTargetModel` = SheafHom(N, J) are the chosen models. `derivedTensorHomModelMap` is the chain map

Tot(A ⊗ SheafHom(N, I)) → SheafHom(N, Tot(A ⊗ I)) → SheafHom(N, J),

the complex-level morphism `tensorHomInterchange` (the ringed-site form, Tag 0BYT, of the map of Tag 0BYR) followed by the map induced by q.

The comparisons `derivedSheafHomObjectsKInjectiveModelIso` (RSheafHom(M, L) is the class of SheafHom(N, I)), `derivedTensorObjectsKFlatLeftModelIso` (K ⊗^L L is the class of Tot(A ⊗ I), by the one-sided K-flat comparison of Tag 06YU), `derivedTensorHomSourceIso` and `derivedTensorHomTargetIso` identify the source and target with the classes of the two models. `derivedTensorHomDiagonal` is the class of `derivedTensorHomModelMap` conjugated by the last two, and `derivedTensorHomDiagonal_eq` states this characterisation.

## Watch for

The characterisation holds at the chosen representatives only, not at an arbitrary K-flat representative of K and K-injective representative of L. The module docstring speaks of a ringed space and announces the functoriality of the morphism in K, L and M, its uniqueness and a bundled version on ringed spaces; none of these is in the file, and the namespace `Stacks.SheafOfModules` at its end contains no declaration.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYS](https://stacks.math.columbia.edu/tag/0BYS) | `derivedTensorHomDiagonal_eq` | the characterisation on representatives |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 54 declarations of the source file 10 are kept. The 44 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 20 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
