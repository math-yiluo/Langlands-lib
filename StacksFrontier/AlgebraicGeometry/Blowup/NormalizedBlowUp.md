# Normalized blowup at a closed point

Module `StacksFrontier.AlgebraicGeometry.Blowup.NormalizedBlowUp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose every quasi-compact open of `X` has finitely many irreducible components. `finite_irreducibleComponents_blowUp` proves the same for the blowup of `X` in arbitrary ideal sheaf data `I`. Generic points of the blowup avoid the exceptional divisor, which is an effective Cartier divisor, so they lie over the complement of the support of `I`, where the blowup morphism is an isomorphism. Hence the blowup morphism maps generic points injectively to generic points of `X`, and a quasi-compact open of the blowup, covered by finitely many preimages of affine opens of `X`, has finitely many generic points.

For a point `x` with closed singleton, `normalizedBlowUpScheme` is the normalization of the blowup of `X` in the vanishing ideal sheaf of `{x}`, the ideal of the reduced closed subscheme supported at `x`; the preceding result supplies the finiteness hypothesis of the normalization. `normalizedBlowUp` is the composite of the normalization morphism with the blowup morphism to `X`. Both are abbreviations and take the finiteness hypothesis on `X` and the closedness of `{x}` as explicit arguments. No Nagata assumption is used.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BBS](https://stacks.math.columbia.edu/tag/0BBS) | `normalizedBlowUpScheme` | normalized blowup scheme |
| [0BBS](https://stacks.math.columbia.edu/tag/0BBS) | `normalizedBlowUp` | normalized blowup morphism |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/NormalizedBlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Blowup.mem_genericPoints_iff_forall_specializes_eq`, `Stacks.Blowup.mem_primeIdealOf_of_notMem_basicOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
