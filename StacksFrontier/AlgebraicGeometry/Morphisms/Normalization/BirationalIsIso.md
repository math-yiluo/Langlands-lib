# An integral birational morphism to a normal integral target is an isomorphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integral morphism between integral schemes that is birational, if the target is normal then the morphism is an isomorphism (`isIso_of_isIntegralHom_of_isBirational_of_isNormal`). On a nonempty affine target open U, the ring of sections of the source over the inverse image of U is integral over Γ(Y, U). Birationality identifies their fraction fields, and integrally closedness of Γ(Y, U) forces the two rings to coincide. Isomorphy is then checked on the target affine cover.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AB1](https://stacks.math.columbia.edu/tag/0AB1) | `isIso_of_isIntegralHom_of_isBirational_of_isNormal` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 8.12.10.1 | `isIso_of_isIntegralHom_of_isBirational_of_isNormal` | more general |
| EGA | II 6.1.15 | `isIso_of_isIntegralHom_of_isBirational_of_isNormal` |  |
| EGA | II 8.11.2 | `isIso_of_isIntegralHom_of_isBirational_of_isNormal` | special case |
| EGA | IV 17.15.14.1 | `isIso_of_isIntegralHom_of_isBirational_of_isNormal` | (i), special case |
| EGA | IV 8.12.10 | `isIso_of_isIntegralHom_of_isBirational_of_isNormal` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/BirationalIsIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
