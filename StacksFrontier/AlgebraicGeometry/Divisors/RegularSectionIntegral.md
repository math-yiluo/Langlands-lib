# Nonzero sections of invertible modules on integral schemes

Module `StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X integral and L invertible, `eq_zero_of_map_le_top_eq_zero_of_isIntegral` shows that a global section vanishing on any nonempty open is zero. Its generic germ vanishes; in each nonempty trivializing affine open a section with zero generic germ is killed by a nonzero element of the affine domain, so the section vanishes there. These opens cover X.

For nonzero s, `eq_of_smul_map_le_top_eq_of_isIntegral` gives cancellation of multiplication by `s|_U` on functions on every open U: in a trivializing affine neighbourhood the coordinate of s is nonzero, so domain cancellation applies. Applying this on sections makes `𝒪_X → L` monic (`isRegularSection_of_eval_top_ne_zero`). `isEffectiveCartierDivisor_zeroScheme_of_ne_zero` then uses the regular-section criterion to show the zero scheme is effective Cartier. No Noetherian hypothesis is needed. The injectivity of multiplication by s on every stalk, which the module docstring also lists, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/RegularSectionIntegral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.injective_stalkFunctor_map_unitHomEquiv_symm_of_eval_top_ne_zero`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
