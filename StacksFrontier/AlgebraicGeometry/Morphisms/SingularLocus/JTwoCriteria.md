# The J-2 condition on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoCriteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian ring R, `AlgebraicGeometry.Scheme.isJ2_Spec_iff` identifies the scheme J-2 property of Spec R with the ring property `StacksIsJ2 R`, which asks that the regular locus of each finite type R-algebra be open in its spectrum.

Both directions apply the local criterion `isJ2_tfae` of `StacksFrontier.AlgebraicGeometry.SchemeJTwoLocal.JTwoTFAE`. In one direction it makes the section ring on the whole affine spectrum J-2. In the other the single affine open covering by the entire spectrum suffices. The section ring and R are identified by their canonical isomorphism, which transports the class of finite type algebras.

The module docstring also lists the local characterizations and the inheritance of J-2 by schemes locally of finite type as results of this file; they are not proved here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07R4](https://stacks.math.columbia.edu/tag/07R4) | `isJ2_Spec_iff` | the affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/SingularLocus/JTwoCriteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.isJ2_sectionRing_of_isJ2_affineOpen_noetherianOpen`, `AlgebraicGeometry.Scheme.isOpenCover_affineOpens_le`, `AlgebraicGeometry.Scheme.isOpenCover_preimage`, `AlgebraicGeometry.Scheme.isOpen_regularLocus_affineOpen_iff`, `AlgebraicGeometry.Scheme.isOpen_regularLocus_of_isJ2_affineCover`, `AlgebraicGeometry.Scheme.isRegularLocalRing_iff_of_ringEquiv`, `AlgebraicGeometry.Scheme.preimage_regularLocus`, `AlgebraicGeometry.Scheme.regularLocus_Spec`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
