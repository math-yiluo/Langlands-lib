# Separatedness of relative Proj

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSeparated.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Statements

The morphism from an affine-base chart of a relative homogeneous spectrum to its base open is separated (`Stacks.AlgebraicGeometry.RelativeProjSeparated.isSeparated_toOpen`, `isSeparated_projInclusionToOpen`). For a sheaf graded algebra A on S and assembled data P of type `RelativeProjData` for A, the global structure morphism `P → S` is separated (`isSeparated_toBase`).

## Proof

Each chart uses the separated structure morphism of the ordinary projective spectrum of a graded ring. By the chart pullback condition, restricting the global morphism to an affine open gives that chart up to isomorphism, and separatedness is local on the target. This proves relative separatedness, not properness or absolute separatedness of the scheme. The module docstring also announces that every section of the structure morphism is a closed immersion; that result is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 8.14.1 | `isSeparated_toOpen` | special case |
| EGA | II 8.14.1 | `isSeparated_projInclusionToOpen` | special case |
| EGA | II 3.1.3 | `isSeparated_toBase` |  |
| EGA | II 8.14.1 | `isSeparated_toBase` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSeparated/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section`, `Stacks.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_section`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 8 others belong to declarations left out.
