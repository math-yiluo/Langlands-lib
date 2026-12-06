# Relative dimension under a residue-field isomorphism

Module `StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.LocalizationSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a dimension function `δ` on S, morphisms of schemes `i : Z ⟶ X` and `p : X ⟶ S`, and `z ∈ Z`, suppose `κ(i(z)) → κ(z)` is bijective. Then the relative dimension at z for `p ∘ i` equals the relative dimension at `i(z)` for p (`Stacks.Chow.relativeDimension_comp_of_bijective_residueFieldMap`).

Functoriality of residue-field maps makes this an isomorphism of algebras over κ(p(i(z))). Thus the transcendence degrees agree, and the value of `δ` is the same on both sides. `relativeDimension_comp_isOpenImmersion` applies this to an open immersion. The module docstring announces the localization sequence of Tag 02RC and the restriction of cycles along an open immersion; none of that is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/FlatPullback/LocalizationSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 2 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
