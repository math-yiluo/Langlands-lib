# The dual of a perfect derived object is perfect

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.Duals`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isDirectSummandOfFiniteFree_internalHomSheaf_unit` says the dual of a finite-free summand is a finite-free summand: dualization reverses the retract maps and the dual of a finite free module is finite free. Hence `isStrictlyPerfect_sheafHomComplex_structureSheaf` makes the Hom complex of a strictly perfect P into O[0] strictly perfect. Its degree-n term is the dual of P^{-n}, so the support in degrees is finite.

For perfect K, `isPerfect_derivedDual` models RSheafHom(K, O) on each member of a covering by that ordinary Hom complex on the slice. The proof uses restriction of derived internal Hom, the slice structure-sheaf comparison (`restrictStructureSheafComplexIso`), and the strictly perfect Hom comparison on each local model. These strictly perfect local models establish perfectness of the dual.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JJ](https://stacks.math.columbia.edu/tag/08JJ) | `isPerfect_derivedDual` | the dual of a perfect object is perfect |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 4.6.5.1 | `unitDualFunctor` | more general |
| SGA | 6 I 7.3 | `isPerfect_derivedDual` | perfect ⇒ dual perfect |
| SGA | 6 III 4.9 | `isPerfect_derivedDual` | Case S = X = Y |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/Duals.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
