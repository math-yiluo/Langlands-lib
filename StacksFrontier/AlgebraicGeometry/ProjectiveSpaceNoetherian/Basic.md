# Local Noetherianity of projective space

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceNoetherian.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the total-degree grading of a polynomial ring, every element of the degree-zero part comes from the coefficients (`MvPolynomial.algebraMap_homogeneousSubmodule_zero_surjective`). This gives finite type of the degree-zero part over the coefficient ring (`MvPolynomial.finiteType_homogeneousSubmodule_zero`) and, for a finite variable set, finite type of the whole polynomial ring over degree zero (the instance `MvPolynomial.finiteType_of_homogeneousSubmodule_zero`, through the scalar tower `SetLike.GradeZero.stacks_isScalarTower`, a theorem and not an instance).

`locallyOfFiniteType_terminal_from_projectiveSpaceAtUniverse` uses this to show that the structure morphism of integral projective space is locally of finite type, by factoring it through `Proj.toSpecZero` and `Spec` of the surjection from the coefficients onto degree zero. The same is true after base change, so `projectiveSpaceOver_isLocallyNoetherian` proves that projective n-space over a locally Noetherian scheme is locally Noetherian. The module docstring also lists that projective space over a Noetherian scheme is Noetherian; that result is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.7.1 | `locallyOfFiniteType_terminal_from_projectiveSpaceAtUniverse` | locally of finite type |
| EGA | I 6.3.8 | `projectiveSpaceOver_isLocallyNoetherian` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceNoetherian/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.projectiveSpaceOver_isNoetherian`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `SetLike.GradeZero.isScalarTower` is `SetLike.GradeZero.stacks_isScalarTower` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
