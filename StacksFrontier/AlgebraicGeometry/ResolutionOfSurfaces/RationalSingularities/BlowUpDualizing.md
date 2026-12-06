# Twists on the maximal-ideal blowup and its exceptional curve

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpDualizing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a local ring A the module defines the maximal-ideal blowup X (`blowUpScheme`), its exceptional curve E (`exceptionalCurve`), the sheaves 𝒪_X(n) and 𝒪_E(n) (`twistSheaf`, `curveTwistSheaf`) as integer tensor powers of 𝒪_X(−1) and of its restriction, and the twists `schemeTwist` and `curveTwist`. It supplies the comparison of twisting sheaves under pullback to the exceptional curve (`pullbackTwistSheafIso`), the identification of 𝒪_X(1) with the twisting sheaf of the blowup and of 𝒪_X(n), n ≥ 0, with its tensor powers (`twistSheafOneIso`, `twistSheafNatIso`), and zero and addition identifications on E.

An isomorphism ω_E ≅ (ω_X|_E)(−1), for a module ω_X on X and a module ω_E on E, gives ω_X|_E ≅ ω_E(1) (`nonempty_pullback_dualizing_iso_curveTwist`). This only uses the addition law for twists.

The cohomological step, `isZero_firstCohomology_dualizingTwist`, takes a short exact restriction sequence, quasi-coherence and first-cohomology vanishing for each nonnegative twist of the restriction, and eventual first-cohomology vanishing on the blowup. Twisting the sequence and using exactness carries vanishing down one index at a time, so H¹ of every nonnegative twist on the blowup vanishes. The exact sequence and the two kinds of vanishing are inputs to this result. The module docstring also announces the conormal sheaf of E, an adjunction datum for E ⊂ X and the twisted form ω_X|_E(n) ≅ ω_E(n+1), which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 7.17.4 | `blowUpScheme` | blow-up of Spec O_{S |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/BlowUpDualizing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 27 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
