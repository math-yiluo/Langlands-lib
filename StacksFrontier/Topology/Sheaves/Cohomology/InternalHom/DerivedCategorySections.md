# Global sections of the derived internal Hom on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedCategorySections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X in `TopCat.{u}`, with `HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves on X, the sheaf tensor product additive in each variable and the total tensor complexes existing. For objects L, M of D(𝒪_X), `derivedSheafHomGlobalSectionsEquiv L M` is an additive equivalence

H⁰(X, RSheafHom(L, M)) ≃+ Hom_{D(𝒪_X)}(L, M),

the global case of Tag 08DK, where the left side is degree-zero cohomology of the derived global sections of the derived internal Hom. It is the corresponding equivalence for the ringed site `ringedSite Rc` of opens of X, read on the space.

The module docstring also announces the identification over an arbitrary open U, H⁰(U, RSheafHom(L, M)) = Hom_{D(𝒪_U)}(L|_U, M|_U), and its naturality; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DK](https://stacks.math.columbia.edu/tag/08DK) | `derivedSheafHomGlobalSectionsEquiv` | global sections |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCategorySections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedSheafHomSectionsEquiv`, `Stacks.SheafOfModules.derivedSheafHomSectionsEquiv_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
