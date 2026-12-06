# Finite type at a point and finite-type points

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteTypePoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.finiteTypeAt` for `f : X ⟶ Y` at x requires affine opens `V ∋ x` and `U ⊆ Y` with `V ⊆ f⁻¹U`, such that `𝒪_Y(U) → 𝒪_X(V)` is of finite type. A locally finite type morphism satisfies this at every point (`finiteTypeAt_of_locallyOfFiniteType`): choose the two affine neighbourhoods and apply the criterion on sections.

`AlgebraicGeometry.IsFiniteTypePoint` instead concerns a point s of a scheme S and requires the canonical `Spec κ(s) ⟶ S` (`S.fromSpecResidueField s`) to be locally of finite type and quasi-compact. The module docstring also announces results on closed points (a closed point is a finite type point; on an affine scheme it is a maximal ideal whose residue field is of finite type over the ring); these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01T1](https://stacks.math.columbia.edu/tag/01T1) | `finiteTypeAt` | part (1) |
| [02J1](https://stacks.math.columbia.edu/tag/02J1) | `IsFiniteTypePoint` | finite_type_point |
| [01T1](https://stacks.math.columbia.edu/tag/01T1) | `AlgebraicGeometry.LocallyOfFiniteType` | part (2), and the local finite-type condition in part (3) |
| [06LG](https://stacks.math.columbia.edu/tag/06LG) | `AlgebraicGeometry.LocallyOfFiniteType` | locally algebraic k-scheme, and the local half of algebraic k-scheme |
| [01T1](https://stacks.math.columbia.edu/tag/01T1) | `AlgebraicGeometry.QuasiCompact` | the quasi-compact condition in part (3) |
| [06LG](https://stacks.math.columbia.edu/tag/06LG) | `AlgebraicGeometry.QuasiCompact` | the quasi-compact half of algebraic k-scheme |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.3.2 | `finiteTypeAt` | finite type at x |
| SGA | 3 VIB 1.3 | `AlgebraicGeometry.LocallyOfFiniteType` |  |
| SGA | 4 Vbis 5.2.0 | `AlgebraicGeometry.LocallyOfFiniteType` | partial |
| EGA | I 6.3.1 | `AlgebraicGeometry.LocallyOfFiniteType` | partial |
| EGA | I 6.6.2 | `AlgebraicGeometry.LocallyOfFiniteType` |  |
| EGA | IV 1.3.2 | `AlgebraicGeometry.LocallyOfFiniteType` |  |
| SGA | 1 XIII 1.5 | `AlgebraicGeometry.QuasiCompact` |  |
| SGA | 4 Vbis 4.2.0 | `AlgebraicGeometry.QuasiCompact` | partial |
| SGA | 6 II 3.0 | `AlgebraicGeometry.QuasiCompact` |  |
| SGA | 7 VII 1.3.8 | `AlgebraicGeometry.QuasiCompact` | partial |
| EGA | 0 9.1.1 | `AlgebraicGeometry.QuasiCompact` | special case |
| EGA | I 6.6.1 | `AlgebraicGeometry.QuasiCompact` |  |
| EGA | IV 1.1.1 | `AlgebraicGeometry.QuasiCompact` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteTypePoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finiteType_residueField_of_isClosed_singleton`, `AlgebraicGeometry.isFiniteTypePoint_of_isClosed_singleton`, `AlgebraicGeometry.isMaximal_asIdeal_of_isClosed_singleton`, `Ideal.finiteType_residueField`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 13 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
