# The Hom representation of a differential graded category

Module `StacksFrontier.CategoryTheory.DifferentialGraded.HomRepresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix an object `x` of a differential graded category `A` over a commutative ring `R`. The structure `HomRepresentation A x` packages a differential graded `R`-algebra (`algebra`, standing for `End(x)`), a functor of differential graded categories `functor` from `A` to the differential graded right modules over it (standing for `y ↦ Hom(x, y)`), and degreewise linear equivalences `algebraHom n` and `moduleHom y n` of the degree-`n` parts with `A.Hom x x n` and `A.Hom x y n`. Under these equivalences the differentials are the differential of `A`, and multiplication, the right action and the functorial map are composition in `A`, and the unit is the identity of `x`; these multiplicative conditions are stated as the existence of a homogeneous element with the prescribed underlying value. The structure also carries the induced ordinary functors on closed degree-zero morphisms (`complexesFunctor`) and on homotopy classes (`homotopyFunctor`), with fields saying that they are the canonical ones.

`homRepresentation` (Stacks, Tag 09LE) constructs this data from `endAlgebra A x` and `representableDGFunctor A x`, the equivalences being `DirectSum.rangeGradingEquiv`; each condition is checked on homogeneous elements.

`DifferentialGradedModule.op_algebraMap_smul`: on a differential graded module, the right action of the image of `r : R` in the algebra is the action of `r`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09LE](https://stacks.math.columbia.edu/tag/09LE) | `homRepresentation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/DifferentialGraded/HomRepresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 19 are kept. The 2 left out are not needed by the results for which the extract is made: `DGCategory.HomRepresentation.algebraHom_algebraMap`, `DGCategory.HomRepresentation.algebraMap_mem_grading_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
