# Local cohomology as a colimit over powers of the support ideal

Module `StacksFrontier.RingTheory.LocalCohomology.TorsionColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, an ideal I, and a derived object K, `localCohomologyHomologyIsoColimitExt` identifies degree-q local cohomology with the sequential colimit of the derived Hom groups from R/Iⁿ to K[q]. The theorem includes a universe lift on the local-cohomology module. The transition maps arise by precomposition with R/Iⁿ⁺¹→R/Iⁿ.

With a K-injective representative J, evaluation at 1 identifies the degree-q Hom cochains from R/Iⁿ in degree zero with the elements of `J^q` killed by Iⁿ. Evaluation commutes with differentials and is compatible with the quotient transitions. These torsion submodules build the power-torsion complex as a termwise colimit. Filtered colimits of modules commute with cohomology, and K-injectivity converts cohomology of the Hom complexes into morphisms in the derived category. Naturality of that conversion under precomposition identifies the transition maps before transporting back to K.

The Ext systems, the power-torsion complex and local cohomology are those of `StacksFrontier.RingTheory.Dualizing.DerivingTorsion.Basic`. The module docstring also announces that local cohomology is the homotopy colimit of the derived Hom system; that statement is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0954](https://stacks.math.columbia.edu/tag/0954) | `localCohomologyHomologyIsoColimitExt` | cohomology-module identification |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.1.6 | `preservesColimitsOfShape_homologyFunctor` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/TorsionColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 37 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.instHasCountableCoproductsDerivedCategoryModuleCat_stacksFrontier`, `Stacks.LocalCohomology.localCohomology_isHomotopyColimit_derivedHomPowers`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
