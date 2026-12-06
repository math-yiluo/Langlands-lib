# Cone triangles and triangles of admissible short exact sequences

Module `StacksFrontier.Algebra.DifferentialGraded.Module.MappingConeTriangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an admissible short exact sequence K → L → M of right DG modules over a DG algebra over a commutative ring, `mappingConeToQuotient` sends (y,x) in C(f) to g(y). With compatible graded splittings, `quotientToMappingCone` takes m to (s(m),−δ(m)), where δ(m) = π(d_L(s(m))). It is a DG section and `mappingConeSectionHomotopy` proves that the other composite is homotopic to the identity.

`DifferentialGradedModule.exists_mappingConeTriangle_iso_associatedTriangle` (Tag 09KF, part (1)) gives an isomorphism of triangles in K(A) using the identity on K and L and the class of this cone-to-quotient map. The triangle `mappingConeTriangle` uses the negative of the cone projection as its final arrow; `mappingConeBoundaryHomotopy` identifies that arrow with the connecting map after the comparison. Conversely, `exists_associatedTriangle_iso_mappingConeTriangle` (part (2)) starts from any f, factors it through an admissible monomorphism into a DG module homotopy equivalent to L, and obtains the triangle isomorphism by comparing the two cones. It does not require f itself to be admissible.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KF](https://stacks.math.columbia.edu/tag/09KF) | `exists_mappingConeTriangle_iso_associatedTriangle` | part (1) |
| [09KF](https://stacks.math.columbia.edu/tag/09KF) | `exists_associatedTriangle_iso_mappingConeTriangle` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.1 | `exists_mappingConeTriangle_iso_associatedTriangle` | DG modules over a DGA |
| SGA | 4 XVII 1.1.1 | `exists_associatedTriangle_iso_mappingConeTriangle` | DG modules over a DGA |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/MappingConeTriangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 17 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.mappingConeToQuotient_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
