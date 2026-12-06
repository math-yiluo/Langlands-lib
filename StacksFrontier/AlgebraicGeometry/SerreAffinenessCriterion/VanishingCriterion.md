# Serre affineness from first cohomology of quasi-coherent ideals

Module `StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.VanishingCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact scheme `X`, `isAffine_of_forall_isZero_H1_ideal` proves that `X` is affine if `H¹(X, 𝓘)` vanishes for every quasi-coherent sheaf of ideals `𝓘 ⊆ 𝒪_X`. The hypothesis uses the first right derived functor of evaluation on the whole open. Vanishing gives an affine basic neighborhood of each closed point by lifting separating functions from closed subschemes. It also makes the equations defining a finite basic-open cover generate the unit ideal by lifting `1` through a finite free sheaf. The proof combines those conditions with the finite affine basic-cover criterion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XF](https://stacks.math.columbia.edu/tag/01XF) | `isAffine_of_forall_isZero_H1_ideal` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.2.1 | `isAffine_of_forall_isZero_H1_ideal` | (d')⇒(a) |
| EGA | IV 1.7.17 | `isAffine_of_forall_isZero_H1_ideal` | (d') => affine |
| EGA | III 1.4.7 | `isAffine_of_forall_isZero_H1_ideal` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/VanishingCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
