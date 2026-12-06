# Jacobson schemes and finite-type points

Module `StacksFrontier.AlgebraicGeometry.Morphisms.JacobsonPoints.Tfae`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme S, `AlgebraicGeometry.jacobsonSpace_finiteTypePoints_tfae` proves equivalence of these conditions: S is Jacobson; its finite-type points are exactly its closed points; every locally finite-type morphism `T → S` sends closed points to closed points; and such morphisms additionally induce finite residue-field extensions there.

For the first implication, closed points map to closed points over a Jacobson base and are closed in their scheme-theoretic fibers, where the closed-point criterion gives finite residue degree. Conversely, preservation of closed points applied to `Spec κ(s) → S` makes every finite-type point closed; closed points are finite-type points by the existence of a finite-type point in each nonempty locally closed subset. The closure of the finite-type points of any closed subset is the subset itself, which gives the Jacobson property when finite-type and closed points coincide. The residue-field extension uses the map induced by `T → S`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01TB](https://stacks.math.columbia.edu/tag/01TB) | `jacobsonSpace_finiteTypePoints_tfae` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 10.4.7 | `jacobsonSpace_finiteTypePoints_tfae` | (1) => (3) |
| EGA | IV 10.9.2 | `jacobsonSpace_finiteTypePoints_tfae` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/JacobsonPoints/Tfae.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
