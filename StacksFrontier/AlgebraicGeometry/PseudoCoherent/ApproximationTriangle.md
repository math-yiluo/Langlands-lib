# Pseudo-coherence from a derived approximation

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.ApproximationTriangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a distinguished triangle A → B → C → A[1], if A → B is an isomorphism on cohomology above m and an epimorphism in degree m, `isZero_homology_obj₃_of_distinguished` shows that C has zero cohomology in degrees at least m. Exactness makes the connecting map both monic and zero in this range.

`isPseudoCoherentFrom_of_approximation` applies this to a morphism from an m-pseudo-coherent A with the same cohomology conditions. The cone is m-pseudo-coherent by its vanishing range, so the triangle closure property gives m-pseudo-coherence of B.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 1.4.2 | `isZero_homology_obj₃_of_distinguished` | (ii) ⇒ (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/ApproximationTriangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
