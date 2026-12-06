# Finite type of a Rees algebra sheaf

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebraSheafFiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an affine open `U`, the ring of sections of the Rees algebra sheaf of `I` is identified with the ordinary Rees algebra of `I(U)` (`reesSectionsRingEquiv`, a case of `ReesModel.totalSectionsEquiv`). The comparison passes from the Rees algebra to the graded section ring of `reesSituation I` and of the model situation, then identifies the nonnegative graded section ring with the integer-indexed total ring, since all negative pieces vanish (`Stacks.RelativeProj.Situation.sectionRingTotalEquiv`), and then uses the affine comparison with the sheafified total ring. These identifications carry the coefficient-ring map to the structural ring map of the sheaf (`reesSectionsRingEquiv_algebraMap`).

If each `I(U)` is finitely generated for affine `U`, the Rees algebra sheaf is of finite type, that is, its structural ring map from `Γ(X, U)` is of finite type over every affine open `U` (`isFiniteType_reesAlgebraSheaf`): apply finite generation of the ordinary Rees algebra over its coefficient ring and transport across the comparison. On a locally Noetherian scheme the ideal hypothesis is automatic (`isFiniteType_reesAlgebraSheaf_of_isLocallyNoetherian`).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 19.4.10 | `isFiniteType_reesAlgebraSheaf_of_isLocallyNoetherian` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebraSheafFiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
