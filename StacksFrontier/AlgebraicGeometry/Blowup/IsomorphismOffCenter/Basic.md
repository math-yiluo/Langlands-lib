# Blowup over an open disjoint from the centre

Module `StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be ideal sheaf data on a scheme `X` and `U` an affine open with `I.ideal U = ⊤`. `isIso_projInclusionToOpen_of_ideal_eq_top` shows that the structure morphism from `Proj` of the local Rees algebra over `U` to `U` is an isomorphism. The proof uses the chart at the section `1` of `I(U)`: its affine blowup algebra `Γ(X, U)[I/1]` is `Γ(X, U)`, and the chart is all of `Proj`, since every homogeneous element of positive degree is a multiple of the degree-one element attached to `1`.

An affine open disjoint from the support of `I` has `I.ideal U = ⊤`. `isIso_morphismRestrict_of_iSup` states that a morphism is an isomorphism over an open `W` if it is one over the members of a cover of `W` (Zariski locality of isomorphisms on the target). Applied to the affine opens of `W`, it gives `isIso_blowUpToBase_restrict_of_subset_compl_support`: the blowup morphism `blowUpToBase I` restricts to an isomorphism over every open `W` disjoint from the support of `I`. `isIso_blowUp_restrict_compl_support` (Tag 02OS) is the case of the complement of the support.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02OS](https://stacks.math.columbia.edu/tag/02OS) | `isIso_blowUp_restrict_compl_support` | isomorphism_off_center |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 XVIII 2.1 | `isIso_blowUp_restrict_compl_support` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/IsomorphismOffCenter/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
