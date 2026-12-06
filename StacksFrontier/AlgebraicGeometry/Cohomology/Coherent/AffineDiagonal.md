# An affine diagonal implies quasi-separatedness

Module `StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.AffineDiagonal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The instance `quasiSeparatedSpace_of_isAffineHom_diagonal` gives quasi-separatedness of a scheme whose diagonal over the terminal scheme is affine. An affine morphism is quasi-compact, so the structure morphism has quasi-compact diagonal; quasi-separatedness then passes to the underlying space.

The tables below cite the Mathlib declarations `Scheme.IsSeparated.isSeparated_terminal_from`, `IsSeparated.isClosedImmersion_diagonal` and `IsClosedImmersion.instIsAffineHom`, which together say that a separated scheme has affine diagonal. The module docstring also announces the characterization of an affine diagonal by intersections of affine opens and by an affine open cover; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BDX](https://stacks.math.columbia.edu/tag/0BDX) | `AlgebraicGeometry.Scheme.IsSeparated.isSeparated_terminal_from` | separated case: the structure morphism is separated |
| [0BDX](https://stacks.math.columbia.edu/tag/0BDX) | `AlgebraicGeometry.IsSeparated.isClosedImmersion_diagonal` | separated case: the diagonal is a closed immersion |
| [0BDX](https://stacks.math.columbia.edu/tag/0BDX) | `AlgebraicGeometry.IsClosedImmersion.instIsAffineHom` | separated case: closed immersions are affine |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 2.9.1 | `AlgebraicGeometry.IsClosedImmersion.instIsAffineHom` | special case |
| SGA | 3 XXV 4.3 | `AlgebraicGeometry.IsClosedImmersion.instIsAffineHom` | partial |
| EGA | I 4.2.3 | `AlgebraicGeometry.IsClosedImmersion.instIsAffineHom` | more general |
| EGA | II 1.2.2 | `AlgebraicGeometry.IsClosedImmersion.instIsAffineHom` |  |
| EGA | II 1.6.2 | `AlgebraicGeometry.IsClosedImmersion.instIsAffineHom` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/AffineDiagonal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isAffineHom_diagonal_of_affineOpenCover`, `AlgebraicGeometry.isAffineHom_diagonal_tfae`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
