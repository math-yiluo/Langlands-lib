# Descending a linear map and detecting an isomorphism at finite stage

Module `StacksFrontier.RingTheory.FinitePresentation.ModuleDescent.LinearMapDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The two results of `Stacks.FinitePresentation.ColimitDescent` use a system of `A`-algebras `R_i` over a nonempty directed preorder with transition maps `φ` (`TransitionSystem`) and compatible maps `ψ i : R_i → S` (`IsCoconeAlg`). The hypothesis `IsModuleColimit φ ψ M` says that `S ⊗[A] M` is the colimit of the `R_i ⊗[A] M`.

- `statement_three` (Stacks 05LI (3)): assume `IsModuleColimit` for `M` and `N` finitely presented over `A`. Every `S`-linear map `v : S ⊗[A] N → S ⊗[A] M` comes from an `R_i`-linear map `R_i ⊗[A] N → R_i ⊗[A] M` for some `i`, in the sense that the two agree after composing with the canonical maps to the tensors over `S`.
- `statement_four` (Stacks 05LI (4)): assume `IsModuleColimit` for `M` and for `N`, `M` finite and `N` finitely presented. If the base change of `u : M → N` to `S` is bijective, so is its base change to some `R_i`.

For the first, lift the images of finitely many generators of `N` and pass to a stage where the finitely many relations hold; right exactness of the tensor product gives the descended map. For the second, descend the inverse by `statement_three`, then use the two colimit properties and finite generation to reach one stage where both inverse identities hold.

The module docstring also announces four statements for a filtered colimit of rings; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05LI](https://stacks.math.columbia.edu/tag/05LI) | `statement_three` | (3) |
| [05LI](https://stacks.math.columbia.edu/tag/05LI) | `statement_four` | (4) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FinitePresentation/ModuleDescent/LinearMapDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 7 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
