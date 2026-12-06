# The closed subscheme of an extended ideal

Module `StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.PrincipalPowerSubscheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I ⊆ A` be an ideal of a commutative ring and `g : X → Spec A`. In `Stacks.PuncturedSpectrumPicard`, `baseIdealSheaf_eq_comap` identifies `I𝒪_X` with the inverse image of the ideal sheaf of I, by comparing the ideals on affine opens. `quotientSpec_ker` computes that ideal sheaf as the kernel of `Spec (A/I) → Spec A` by the quotient-ring kernel formula.

Taking the base change gives `baseIdealSheaf_eq_ker_pullback_fst`. Since the base-changed morphism is a closed immersion, the subscheme cut out by `I𝒪_X` is isomorphic to `X×_(Spec A)Spec (A/I)` (`baseIdealSubschemeIsoPullback`), compatibly with its inclusion into X (`baseIdealSubschemeIsoPullback_hom_fst`). The ideal need not be principal and g need not be flat. The module docstring also announces the special case of a power of a principal ideal, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PuncturedSpectrumPicard/PrincipalPowerSubscheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.PuncturedSpectrumPicard.baseIdealSheaf_comap`, `Stacks.PuncturedSpectrumPicard.principalPowerSubschemeIsoPullback`, `Stacks.PuncturedSpectrumPicard.principalPowerSubschemeIsoPullback_hom_fst`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
