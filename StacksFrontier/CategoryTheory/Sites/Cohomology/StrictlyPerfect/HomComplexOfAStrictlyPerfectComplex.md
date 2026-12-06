# Product and finite-sum terms of the internal Hom complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site with sheafification of abelian groups and `WEqualsLocallyBijective`. For arbitrary source E and target F, the projections `homDegreeProjection` from degree n of the internal Hom complex exhibit it as the product of the internal Hom sheaves from E⁻ᑫ to Fⁿ⁻ᑫ over integer q. The theorem `homDegreeIsLimit` verifies this by reading local homogeneous cochains as their component maps on slices.

If E has finitely many nonzero terms, all but finitely many factors vanish, since internal Hom out of a zero sheaf is zero (`internalHomSheaf_isZero_of_isZero`). The isomorphism `strictlyPerfectHomDegreeIso` identifies the degree-n term with the corresponding coproduct, through `productCoproductIsoOfFiniteSupport`, which identifies a product with the coproduct in a preadditive category when all but finitely many factors are zero. This conclusion needs finite support but not a finite-free-summand condition on the terms; it is degreewise and not a derived comparison theorem.

The module docstring also announces lemmas characterising the inverse of this isomorphism on coproduct inclusions; those lemmas are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JH](https://stacks.math.columbia.edu/tag/08JH) | `strictlyPerfectHomDegreeIso` | finite direct-sum terms and Hom differential |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexOfAStrictlyPerfectComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 10 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.productCoproductIsoOfFiniteSupport_inv_π_of_ne`, `AlgebraicGeometry.RingedSite.productCoproductIsoOfFiniteSupport_inv_π_self`, `AlgebraicGeometry.RingedSite.strictlyPerfectHomDegreeIso_hom_comp_desc`, `AlgebraicGeometry.RingedSite.strictlyPerfectHomDegreeIso_inv_homDegreeProjection`, `AlgebraicGeometry.RingedSite.strictlyPerfectHomDegreeIso_inv_homDegreeProjection_aux`, `AlgebraicGeometry.RingedSite.strictlyPerfectHomDegreeIso_inv_homDegreeProjection_of_ne`.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
