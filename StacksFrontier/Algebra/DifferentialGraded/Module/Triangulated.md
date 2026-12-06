# The triangulation of the DG homotopy category

Module `StacksFrontier.Algebra.DifferentialGraded.Module.Triangulated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring, `DifferentialGradedModule.instIsTriangulatedHomotopyCategory'` proves the octahedron axiom for the admissible-short-exact-sequence pretriangulation of K(A). It represents two composable homotopy classes by DG maps, replaces the pair by admissible monomorphisms up to homotopy equivalence, and applies the octahedron for that pair. The four triangles are detected by the characterization of distinguished triangles in this pretriangulation. `isoSquare_hom` converts a commuting square for inverse isomorphisms into one for the isomorphisms. That pretriangulation, `instPretriangulatedHomotopyCategory'`, is not a global instance and is made a local instance in this file; the octahedron is proved for it and not for the cone triangles.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KJ](https://stacks.math.columbia.edu/tag/09KJ) | `instIsTriangulatedHomotopyCategory'` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 1.2.2 | `instIsTriangulatedHomotopyCategory'` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/Triangulated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
