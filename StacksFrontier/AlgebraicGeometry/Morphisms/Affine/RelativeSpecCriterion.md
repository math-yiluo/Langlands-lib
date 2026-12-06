# Recognizing an affine scheme as a relative spectrum

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Affine.RelativeSpecCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine f : X → S and a quasi-coherent sheaf 𝒜 of commutative 𝒪_S-algebras, an isomorphism e : f_*𝒪_X ≅ 𝒜 yields `relativeSpecOverIsoOfAlgebraIso`, an isomorphism X ≅ Spec_S(𝒜) over S. The comparison morphisms `toRelativeSpecOfAlgebraIso` and `fromRelativeSpecOfAlgebraIso` are glued from the two mutually inverse algebra maps through the canonical identification of the pushed-forward structure sheaf of Spec_S(𝒜) with 𝒜; `pushforwardAlgebraMap_toRelativeSpecOfAlgebraIso` and `pushforwardAlgebraMap_fromRelativeSpecOfAlgebraIso` say that they induce exactly those algebra maps. Their composites are identities because morphisms over S into a scheme affine over S are determined by the maps on pushed-forward structure algebras.

For a morphism 𝒜 → ℬ of quasi-coherent algebras, `relativeSpecMapOfAlgebraHom` gives Spec_S(ℬ) → Spec_S(𝒜) over S, and `pushforwardAlgebraMap_relativeSpecMapOfAlgebraHom` computes its map on pushed-forward structure sheaves as the given algebra map under the canonical identifications. The instance `isAffineHom_over_mk_hom` records that `(Over.mk h).hom` is affine when h is.

The module docstring also announces the isomorphism X ≅ Spec_S(f_*𝒪_X) for the algebra f_*𝒪_X itself and the characterization of affine morphisms as relative spectra; these are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.1.6 | `toRelativeSpecOfAlgebraIso` |  |
| SGA | 3 III 0.1.7 | `relativeSpecOverIsoOfAlgebraIso` | (a) |
| EGA | II 8.5.1 | `relativeSpecMapOfAlgebraHom` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Affine/RelativeSpecCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 8 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.affineOverIso`, `AlgebraicGeometry.affineOverOfIsAffineHom`, `AlgebraicGeometry.affinePushforwardAlgebraFunctor_obj`, `AlgebraicGeometry.isAffineHom_iff_exists_relativeSpecIso`, `AlgebraicGeometry.relativeSpecPushforwardAlgebraIso`, `AlgebraicGeometry.relativeSpecPushforwardAlgebraIso_hom`, `AlgebraicGeometry.relativeSpecPushforwardAlgebraIso_inv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
