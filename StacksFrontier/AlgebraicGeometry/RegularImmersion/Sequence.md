# Spreading out regularity of a sequence

Module `StacksFrontier.AlgebraicGeometry.RegularImmersion.Sequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sequence in a flat, finitely presented commutative algebra A → B, regularity at a prime can be spread to a basic neighbourhood when the partial quotients are flat there.

`partialIdeal` is the ideal spanned by an initial segment of the finite sequence. The elementwise tests, including `isSMulRegular_quotientMap_iff`, express injectivity of multiplication in a localized quotient by clearing denominators in ideal-membership relations over B.

The theorem `exists_notMem_isWeaklyRegular_away_of_isRegular_atPrime` assumes that a prime q contains every term, the image sequence in the localization at q is regular, and all its partial quotients there are A-flat. It finds a single g outside q such that the image sequence in B localized away from g is weakly regular. With the same hypotheses on A → B and q, `exists_notMem_isWeaklyRegular_away` instead starts with quasi-regularity over B and A-flatness of the quotient by the full sequence.

The first proof spreads flatness of all the partial quotients to one basic open. Flatness of each successive quotient makes the preceding multiplication kernel finitely generated there. Since the kernels vanish at q, one product of elements outside q kills them after localization. The second theorem obtains its stalk hypotheses from the regularity and flatness theorem for relative quasi-regular sequences.

Both conclusions are stated using `IsWeaklyRegular`. This is the algebraic neighbourhood step associated with Tag 063U. References also include Tag 062Y.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.3.8 | `exists_notMem_isWeaklyRegular_away_of_isRegular_atPrime` | (a), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularImmersion/Sequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
