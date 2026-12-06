# Cartier property for a pulled-back nonzero section

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFlatFamily`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : Y → X` have integral source, and let s be a global section of an invertible `𝒪_X`-module L. If the global section `g^*s` is nonzero, the scheme-theoretic inverse image of the zero scheme of s is an effective Cartier divisor (`AlgebraicGeometry.isEffectiveCartierDivisor_comap_zeroScheme_of_ne_zero`). The proof identifies the inverse image with the zero scheme of `g^*s` (`Stacks.Divisors.zeroScheme_pullback`) and applies the fact that a nonzero section of an invertible module on an integral scheme cuts out an effective Cartier divisor. The section need not be nonvanishing at every point.

The module docstring is about flatness of the universal family over an open of the parameter space; of the results it lists, the file contains only this lemma.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFlatFamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 1 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
