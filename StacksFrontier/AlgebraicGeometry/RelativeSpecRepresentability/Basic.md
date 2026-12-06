# Affine section maps and basic-open localization for relative spectra

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecRepresentability.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine scheme X and any scheme T, `affineHomEquiv` identifies morphisms T ⟶ X with ring maps Γ(X, ⊤) ⟶ Γ(T, ⊤), using the map to the spectrum of global sections and the isomorphism X ≅ Spec Γ(X, ⊤). Its forward map takes the component on global sections.

If A is a quasi-coherent algebra sheaf on the affine X, then `isLocalization_sections_basicOpen` identifies A(X_a) as the localization of A(X) away from the image of a ∈ Γ(X, ⊤). The module localization criterion for quasi-coherence supplies the ring localization. `sectionsLift` extends any ring map out of A(X) sending that image to a unit, `res_comp_sectionsLift` identifies its composite with restriction, and `sections_basicOpen_hom_ext` gives uniqueness. Here `res` and `unitTop` are the restriction from global sections and the structure map on global sections.

Auxiliary lemmas: restriction maps of a presheaf on a preorder compose (`map_homOfLE_comp`, `map_homOfLE_self`, `map_homOfLE_comp_self`); a global section restricts to a unit on any open inside its basic open (`isUnit_res_of_le_basicOpen`); ring maps out of Γ(X, X_a) for affine X are determined by their composites with restriction from global sections (`presheaf_basicOpen_hom_ext`); and `isoSpec_inv_appTop` computes the global component of the inverse of X ≅ Spec Γ(X, ⊤).

The module docstring also announces the functor of relative-spectrum pairs and its representability by Spec A(X) over an affine base (Tags 01LR, 01LT); these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.6.2 | `isLocalization_sections_basicOpen` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecRepresentability/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 17 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
