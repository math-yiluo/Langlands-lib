# Differential graded categories and induced ordinary functors

Module `StacksFrontier.Algebra.DGA.DGCategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A `DGCategory` over a commutative ring has, for each pair of objects, degree-indexed modules of morphisms, a square-zero differential of degree +1, and degree-additive bilinear composition. It records closed identities in degree zero, associativity with the necessary degree equalities, and the signed Leibniz rule for composition.

## Main definitions and results

- `DGCategory.Comp` has the same objects, with closed degree-zero morphisms (`Cocycle`). Their composition `compCocycle` is closed by the Leibniz rule.
- `DGCategory.K` has the same objects and morphisms `HomotopyClass`: two cocycles are identified if their difference is the differential of a degree −1 morphism. Closed degree-zero maps take boundaries to boundaries by composition on either side, so `compK` descends to the quotient and gives a category. `compToK` sends a closed map to its class.
- A `DGCategory.DGFunctor` gives an object map and degreewise linear maps preserving differentials, identities and composition. It preserves cocycles and the boundary relation, giving `DGFunctor.onComp` and `DGFunctor.onK`. The theorem `dgFunctor_induces_functors` specifies the maps on objects and representatives, and states that they commute with the quotient functors.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09L5](https://stacks.math.columbia.edu/tag/09L5) | `DGCategory` |  |
| [09L6](https://stacks.math.columbia.edu/tag/09L6) | `DGFunctor` |  |
| [09L8](https://stacks.math.columbia.edu/tag/09L8) | `dgFunctor_induces_functors` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 1.2.1 | `instCategoryComp` | more general |
| SGA | 4½ Etat_0 1.2.2 | `K` |  |
| SGA | 4 XVII 2.2.8 | `HomotopyClass` | absolute (non-fibered) |
| SGA | 4½ Etat_0 1.2.2 | `compK` |  |
| SGA | 4½ Etat_0 1.2.2 | `instCategoryK` | more general |
| SGA | 4½ Etat_0 1.2.2 | `compToK` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DGA/DGCategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 82 declarations of the source file 65 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
