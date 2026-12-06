# Checking quasi-regularity on a chosen open

Module `StacksFrontier.AlgebraicGeometry.RegularImmersion.OpenIndependence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An immersion of schemes can be tested for quasi-regularity using the defining ideal of its closed factor through any admissible open. For a base-changed immersion this allows the test to use the preimage of the original canonical open.

`idealRestriction` transports an ideal subsheaf along an open immersion by identifying sections with sections on the image open. For any morphism, `idealExtension` is an ideal on the target whose sections are those with pullback in the specified ideal on the source. The restriction lemmas transport local generators and identify the restriction of the defining ideal of a composite with an open immersion with the defining ideal of its first factor.

For a closed immersion j, `definingIdealQuotient_support_eq_range` identifies the support of the quotient by its defining ideal with the image of j. Given an immersion i and a factorization through an open U with closed factor j, `isQuasiRegularImmersion_iff_of_open` identifies quasi-regularity of i with quasi-regularity of the defining ideal of j on U.

For a cartesian square defining i′ by base change along p, `baseChangeLiftCoborder` is the closed factor of i′ into the preimage under p of `i.coborderRange`. Under an immersion instance for i′, `isQuasiRegularImmersion_baseChange_iff` tests quasi-regularity of i′ on the defining ideal of this factor.

The support calculation presents the quotient as the pushforward of the source structure sheaf. `isQuasiRegularImmersion_iff_of_open` compares `j` with the canonical closed factor through the open immersion `U ⟶ i.coborderRange` (`isQuasiRegularIdealSheaf_comp_open_iff`, using `isQuasiRegularIdealSheaf_iff_exists_affine_generators`): affine generating families move along flat restriction maps and along the isomorphisms of section rings of an open immersion (`isGeneratedByOn_restriction`, `isGeneratedByOn_image_iff`, `isGeneratedByOn_mono`). The pulled-back closed factor is constructed by the universal property of a pullback.

This is the independence clause for the quasi-regular case, part (4) of Tag 063J. `isQuasiRegularImmersion_baseChange_iff` only relocates the test for `i′`; it does not say that `i′` is quasi-regular when `i` is.

References also include Tag 063G, Tag 01QO.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [063J](https://stacks.math.columbia.edu/tag/063J) | `isQuasiRegularImmersion_iff_of_open` | part (4): independence of the chosen open |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 16.9.2 | `isQuasiRegularIdealSheaf_comp_open_iff` | independence of U |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularImmersion/OpenIndependence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
