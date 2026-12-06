# Étale lifting across an affine closed immersion

Module `StacksFrontier.AlgebraicGeometry.Etale.LiftAcrossClosedImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : Z ↪ X be a closed immersion of affine schemes and p : Z′ → Z étale with Z′ affine. `Stacks.Etale.exists_etale_lift_of_isClosedImmersion` gives an affine étale X′ → X and an isomorphism Z′ ≅ Z ×_X X′ over Z.

On global sections R → S is surjective with kernel I and T is étale over S. An étale lift C over R gives a surjection C → T with kernel IC. `exists_ringEquiv_tensorProduct_of_ker_eq_map` obtains S ⊗_R C ≅ T compatibly with S → T by identifying the tensor product with C/IC. `exists_iso_pullback_spec_of_ringEquiv` turns this ring equivalence into the pullback isomorphism over Spec S, which is transported back along the affine identifications. All three input schemes in the lifting theorem are affine.

The Zariski-local statement for arbitrary schemes that the module docstring announces is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [057R](https://stacks.math.columbia.edu/tag/057R) | `exists_etale_lift_of_isClosedImmersion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Etale/LiftAcrossClosedImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Etale.exists_etale_iso_pullback_of_isOpenImmersion`, `Stacks.Etale.exists_etale_openCover_isomorphic_pullback_of_isClosedImmersion`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
