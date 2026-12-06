# Spreading out a regular sequence on a fibre

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.SequenceSpreadingOut`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let B be a flat finitely presented A-algebra, q a prime of B, and p = q ∩ A. If a finite sequence from B is regular in B_q/pB_q, `isRegular_atPrime_and_flat_quotients_of_isRegular_fibre` gives regularity in B_q and A-flatness of the quotients of B_q by every initial segment. It applies the non-Noetherian local criterion of Tag 0470 to the flat local map A_p → B_q, which is essentially of finite presentation.

If the elements also lie in q, `exists_notMem_isWeaklyRegular_and_flat_quotient_away` (Tag 062Y (3) for a sequence) gives g ∉ q such that the sequence is weakly regular in B_g and B_g/(f₁, …, f_r)B_g is flat over A. Weak regularity is spread out to some B_{g₁} using the flat initial-segment quotients, and flatness of the full quotient to some B_{g₂} by openness of the flat locus (Tag 00RC); g = g₁g₂ serves for both. The conclusion on B_g is weak regularity, not regularity.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.3.8 | `exists_notMem_isWeaklyRegular_and_flat_quotient_away` | (c), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/SequenceSpreadingOut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
