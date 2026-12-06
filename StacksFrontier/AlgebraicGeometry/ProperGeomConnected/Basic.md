# Connected fibres of the map to the spectrum of global functions

Module `StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A Noetherian space has finitely many connected components because its finitely many irreducible components map onto them (`Stacks.AlgebraicGeometry.ProperGeomConnected.finite_connectedComponents_of_noetherianSpace`). Finitely many connected components are open, since each complement is a finite union of closed components (`isOpen_connectedComponent_of_finite`).

For a scheme with Noetherian underlying space and a ring of global functions integral over a field, `isConnected_preimage_singleton_toSpecΓ_of_integral` shows that every set-theoretic fibre of the canonical map to the spectrum of global functions is connected. Splitting global functions over the finite disjoint cover by components gives a finite product of rings with no nontrivial idempotents, each integral over the field and with one prime. The target is therefore discrete with as many points as there are components. Density makes the map onto, and its induced map from connected components is bijective.

For a proper scheme over a field, global functions are integral over the field by universal closedness (`isIntegral_toSpecΓ_algebraMap`) and the space is Noetherian by quasi-compactness and local Noetherianity (`noetherianSpace_of_isProper`), yielding `isConnected_preimage_singleton_toSpecΓ`. If the global-functions ring is nontrivial with no nontrivial idempotents, its spectrum has one point, so the scheme is connected (`connectedSpace_of_isProper_of_isIdempotentElem`). These statements concern connectedness, not geometric connectedness: the module docstring also announces surjectivity of `X.toSpecΓ` as a separate result, the statement for the scheme-theoretic fibre and a criterion for geometrically connected fibres, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 7.8.6.1 | `connectedSpace_of_isProper_of_isIdempotentElem` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperGeomConnected/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 7 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProperGeomConnected.connectedSpace_fiber_toSpecΓ`, `Stacks.AlgebraicGeometry.ProperGeomConnected.geometricallyConnected_toSpecΓ_iff_isIdempotentElem`, `Stacks.AlgebraicGeometry.ProperGeomConnected.isProper_toSpecΓ`, `Stacks.AlgebraicGeometry.ProperGeomConnected.surjective_toSpecΓ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
