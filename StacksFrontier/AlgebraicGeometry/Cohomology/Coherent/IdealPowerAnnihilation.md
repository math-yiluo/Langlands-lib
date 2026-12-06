# Annihilation by an ideal power via scheme-theoretic support

Module `StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.IdealPowerAnnihilation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module of finite type, `idealPowerMultiple_eq_bot_iff_pow_le_schemeTheoreticSupport` says that multiplying the sheaf by the `n`-th power of an ideal gives zero exactly when that power is contained in the annihilator ideal defining the scheme-theoretic support. Here the product of the sheaf by the power is the library's `idealPowerMultiple`, the least subsheaf containing the products of sections over all affine opens, and `idealPowerMultiple_eq_bot_iff` tests its vanishing on affine opens; there this is the module annihilator criterion.

On a quasi-compact locally Noetherian scheme, `exists_pow_le_iff_le_radical` identifies containment of some power of one ideal sheaf in another with containment of the first in the radical of the second; the hard direction `exists_pow_le_of_le_radical` applies the affine statement on each member of a finite affine cover and takes the largest exponent. Together with the identification of the topological support with the underlying set of the scheme-theoretic support, this proves `exists_idealPowerMultiple_eq_bot_iff_supp_subset`: some power annihilates a coherent sheaf on a Noetherian scheme exactly when its support lies in the closed set cut out by the ideal.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Y9](https://stacks.math.columbia.edu/tag/01Y9) | `exists_idealPowerMultiple_eq_bot_iff_supp_subset` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.3.4 | `exists_idealPowerMultiple_eq_bot_iff_supp_subset` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/IdealPowerAnnihilation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.IdealSheafData.exists_pos_pow_le_and_pow_le_of_support_eq`, `AlgebraicGeometry.Scheme.IdealSheafData.radical_eq_radical_of_support_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
