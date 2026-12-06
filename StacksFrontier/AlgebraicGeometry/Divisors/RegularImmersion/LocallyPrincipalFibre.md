# From a fibre Cartier divisor to a relative Cartier divisor

Module `StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.LocallyPrincipalFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → S` be flat and locally of finite presentation, `Z ⊆ X` a closed subscheme, and `x ∈ Z`. Assume the ideal is principal on an affine neighbourhood of x, and the fibre of Z at `f(x)` is effective Cartier near x in `X_(f(x))`. Then `exists_isRelativeEffectiveCartierDivisor_of_ideal_isPrincipal` gives an affine open neighbourhood V of x on which the restriction of Z is a relative effective Cartier divisor for `V.ι ≫ f`: an effective Cartier divisor that is flat over S.

The affine-chart criterion `isRelativeEffectiveCartierDivisor_of_ideal_top_eq_span`, with its special case `isRelativeEffectiveCartierDivisor_comap_of_ideal_eq_span` for a restriction of Z, needs no hypothesis on f: on an affine open V over an affine open W of S, a closed subscheme cut out by a nonzerodivisor a whose quotient Γ(X, V)/(a) is flat over Γ(S, W) is a relative effective Cartier divisor.

The fibre condition makes the image of a chosen local generator a nonzerodivisor in the fibre local ring. The lemma `exists_affineOpen_isRegular_flat_quotient_of_mem_ideal` spreads this to a regular element on a smaller affine neighbourhood with quotient flat over an affine base neighbourhood. The generator still generates the restricted ideal, as recorded by `exists_affineOpen_isRegular_ideal_eq_span_of_fibre`, so the criterion applies. The principal-ideal hypothesis is explicit.

The module docstring also announces the global statement for a locally principal closed subscheme all of whose fibres are effective Cartier divisors; the file does not contain it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [062Y](https://stacks.math.columbia.edu/tag/062Y) | `exists_isRelativeEffectiveCartierDivisor_of_ideal_isPrincipal` | locally_principal_case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/RegularImmersion/LocallyPrincipalFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Divisors.flat_resLE_subschemeι_of_ideal_eq_span`, `Stacks.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
