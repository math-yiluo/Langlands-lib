# Surjectivity on stalks near a point for finite-type targets

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeLocallySurjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed space and `R` a sheaf of rings on its opens, with values in the universe of the points of `X`. For a morphism `φ : G ⟶ F` of sheaves of `R`-modules, `Stacks.SheafOfModules.LocallySurjective.SurjOnStalk φ x` means that the induced map on underlying abelian-group stalks at `x` is surjective. The predicate `LocallySurjOn φ W` says that every section over an open lifts after shrinking around any point of its intersection with `W`.

If `F` is of finite type and `φ` is surjective on the stalk at `x`, `exists_nbhd_locallySurjOn` gives an open neighbourhood `W` of `x` with `LocallySurjOn φ W`. Choose finite local generators of `F` near `x` (`exists_local_generators`: every section is locally an `R`-linear combination of them, the predicate `LocalLinComb`); stalkwise surjectivity lifts each generator after shrinking, and their finitely many neighbourhoods can be intersected. Local linear combinations of the generators now lift by taking the same combinations of their lifts. The local linear combination statement `localLinComb_of_generatingSections` comes from the local surjectivity of the map from the presheaf coproduct of copies of `R` to the free sheaf (`freeUnderlyingPresheafLocallySurjective`) and of the epimorphism from that free sheaf onto the restriction of `F`.

By representing germs by sections, `surjOnStalk_of_locallySurjOn` yields `main_theorem`: there is a neighbourhood on which the map on every stalk is surjective. Finiteness is imposed only on the target, and the conclusion is not surjectivity on sections over the entire neighbourhood. Although the docstrings speak of `O_X`-modules, `R` is any sheaf of rings on the space, not the structure sheaf of `X`, which plays no role.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01B8](https://stacks.math.columbia.edu/tag/01B8) | `main_theorem` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.2.2 | `main_theorem` | generating sections |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FiniteTypeLocallySurjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 22 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.LocallySurjective.surjOnStalk_of_isLocallySurjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
