# The map to a scheme-theoretic image

Module `StacksFrontier.AlgebraicGeometry.LimitMorphismAt.Dominant`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes f : X ⟶ Y, the closed inclusion of its scheme-theoretic image has kernel ideal `ker f` (`AlgebraicGeometry.Scheme.Hom.ker_imageι`), since the image is the closed subscheme of that ideal. Inverse images of affine opens of Y under this closed immersion are affine and cover the image (`imageAffineOpens`, `iSup_imageAffineOpens`).

If f is quasi-compact, the instance `isSchemeTheoreticallyDominant_toImage` makes `f.toImage : X ⟶ f.image` scheme-theoretically dominant; the file presents this as the scheme-theoretic form of Stacks Project Tag 01R8 part (4). The maps on sections over the displayed affine cover are injective, so the kernel ideal sheaf is zero. The dominance instance assumes quasi-compactness; the kernel formula for the closed inclusion does not. The rigidity statement for morphisms into a separated target and the kernel formula after a further composition, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitMorphismAt/Dominant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.ker_imageι_comp`, `AlgebraicGeometry.eq_of_isSchemeTheoreticallyDominant`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
