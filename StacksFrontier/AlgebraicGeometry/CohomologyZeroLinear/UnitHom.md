# Maps out of the structure sheaf as k-linear global sections

Module `StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.UnitHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X → Spec k and an 𝒪ₓ-module M, `unitHomLinearEquivSections` identifies Hom(𝒪ₓ,M) with Γ(X,M) as k-vector spaces, by evaluating a morphism on the unit section. Restrictions of that image determine the corresponding section family; conversely a global section gives this family and thus a morphism. Compatibility with the scalar action gives k-linearity. Composing with the degree-zero cohomology comparison gives `unitHomLinearEquivCohomologyOverFieldZero`. The k-structure on the Hom group is the one given by `Scheme.Modules.linearOverBase f`, and 𝒪ₓ is written `Stacks.Ample.unitModule X`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.7.13 | `unitHomLinearEquivSections` | `Hom_{𝒪_S}(𝒪_S, ℱ) = Γ(S, ℱ)` |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CohomologyZeroLinear/UnitHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
