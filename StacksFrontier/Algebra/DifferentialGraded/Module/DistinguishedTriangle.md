# Distinguished triangles from admissible exact sequences

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DistinguishedTriangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG modules over a DG algebra A over a commutative ring, let f : K → L, g : L → M be an admissible short exact sequence. `DifferentialGradedModule.CompatibleSplittings` packages a graded section s of g and a graded retraction π of f with ker π = im s. The proof of `nonempty_compatibleSplittings` starts with admissible splittings s₀, π₀ and takes s = s₀ − f π₀ s₀, π = π₀.

`associatedTriangleOfSplittings` uses the connecting map π d_L s : M → K[1], read in the homotopy category K(A) using the quotient's shift comparison. `associatedTriangle` chooses compatible splittings, and `associatedTriangleOfSplittings_eq` proves equality with the triangle from any other choice because the connecting maps agree in the homotopy category. Splittings are maps of graded modules and need not commute with the differential.

`IsDistinguishedTriangle` is the predicate of being isomorphic to an associated triangle. The equivalence `isDistinguishedTriangle_iff` permits explicit compatible splittings in the witness, `isDistinguishedTriangle_associatedTriangle` and `isDistinguishedTriangle_associatedTriangleOfSplittings` show that associated triangles are distinguished, and `isDistinguishedTriangle_of_iso` gives invariance under triangle isomorphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09K8](https://stacks.math.columbia.edu/tag/09K8) | `nonempty_compatibleSplittings` | part (1), compatible splittings |
| [09K8](https://stacks.math.columbia.edu/tag/09K8) | `associatedTriangle` | part (1) |
| [09K8](https://stacks.math.columbia.edu/tag/09K8) | `associatedTriangleOfSplittings_eq` | part (1), independence of splittings |
| [09K8](https://stacks.math.columbia.edu/tag/09K8) | `IsDistinguishedTriangle` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 1.2.4 | `associatedTriangleOfSplittings_eq` | splitting independence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DistinguishedTriangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
