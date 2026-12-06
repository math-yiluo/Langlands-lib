# Affineness of the complement of a locally principal support

Module `StacksFrontier.AlgebraicGeometry.Divisors.LocallyPrincipalAffineComplement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be ideal-sheaf data on a scheme X and W an open whose underlying set is the complement of the support of I. `isAffineHom_ι_of_forall_support_inter_eq` proves that the inclusion W → X is an affine morphism if every point has an affine open neighbourhood V on which the support of I is the zero locus of one section a. `inf_eq_basicOpen_of_support_inter_eq` gives W ∩ V = D(a), which is affine, and affineness of the morphism is checked on these neighbourhoods in the target.

`isAffineHom_ι_of_isLocallyPrincipal` derives the zero-locus hypothesis from local principality of I; `isAffineHom_ι_compl_support_of_isLocallyPrincipal` is the case where W is the canonical complement of the support. The support-only criterion does not require I to be locally principal, and the conclusion is affineness of the morphism, not of W. The module docstring also announces the quasi-compactness and retrocompactness consequences and the lemma for a principal ideal on V, which are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07ZT](https://stacks.math.columbia.edu/tag/07ZT) | `isAffineHom_ι_of_forall_support_inter_eq` | the complement is affine over the base already when the support is locally a zero locus of one section |
| [07ZT](https://stacks.math.columbia.edu/tag/07ZT) | `isAffineHom_ι_compl_support_of_isLocallyPrincipal` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/LocallyPrincipalAffineComplement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Divisors.inf_eq_basicOpen_of_ideal_eq_span`, `Stacks.Divisors.isRetrocompact_of_isLocallyPrincipal`, `Stacks.Divisors.quasiCompact_ι_of_isLocallyPrincipal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
