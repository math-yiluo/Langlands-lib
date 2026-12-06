# Regularity of the canonical divisor section

Module `StacksFrontier.AlgebraicGeometry.Divisors.CanonicalSectionRegular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an effective Cartier divisor `D` on a scheme `X`, `canonicalSection_isRegular` proves that the canonical section of `𝒪_X(D)` is regular: its corresponding morphism from the structure sheaf is a monomorphism.

The calculation `evaluation_canonicalHom` identifies that morphism tensored with the ideal sheaf of `D`, via the unit and evaluation isomorphisms, with the ideal-sheaf inclusion into `𝒪_X`. It is a case of the general `evaluation_unitHom_whiskerRight_val_app`: for any sheaf of modules `L` and global section `s` of its dual, the composite of the inverse left unitor, `s` whiskered by `L`, and the evaluation pairing sends a local section `x` of `L` to the value of `s` on `x`. The canonical section is the inclusion viewed as such a functional. The inclusion is a monomorphism, and tensoring by the invertible ideal sheaf is an equivalence and therefore reflects monomorphisms.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01X0](https://stacks.math.columbia.edu/tag/01X0) | `canonicalSection_isRegular` | canonical_section_regular |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/CanonicalSectionRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
