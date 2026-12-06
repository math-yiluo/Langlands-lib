# Rational points and their morphisms from the base field

Module `StacksFrontier.AlgebraicGeometry.Variety.Projective.RationalPointHyperplane`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k and `f : X → Spec k`, `IsRationalPoint` requires the canonical map `k → κ(x)` to be an isomorphism. `residueFieldIsoOfIsRationalPoint` records its inverse as an isomorphism with k. Taking its spectrum and composing with the residue-point morphism gives `ptOfIsRationalPoint` from `Spec k` to X. The inverse field maps cancel after composing with f, giving `ptOfIsRationalPoint_comp`; `ptOfIsRationalPoint_apply` identifies the image point with x. This construction does not require projectivity or finite type.

The module docstring announces the hyperplane of a rational point of a projective space P(V) and its consequences; those results are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 3.4.5 | `IsRationalPoint` |  |
| SGA | 3 V 4.1.2 | `IsRationalPoint` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Projective/RationalPointHyperplane.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 6 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
