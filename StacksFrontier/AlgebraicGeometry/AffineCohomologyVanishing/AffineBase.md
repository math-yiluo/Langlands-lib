# Cohomology over an affine target

Module `StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.AffineBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be quasi-compact and quasi-separated with `S` affine. For a quasi-coherent module `F` on `X`, there is a natural isomorphism `H^q(X, F) ≅ Γ(S, R^q f_* F)` of modules over `Γ(S, ⊤)`, the left side with scalars restricted along `f.appTop`. `cohomologyIsoGlobalSectionsRightDerivedPushforward` proves this as a natural isomorphism of functors on the full subcategory of quasi-coherent modules, for every integer `q` ([Stacks Project, Tag 01XK](https://stacks.math.columbia.edu/tag/01XK)); `affineBaseHigherDirectImageIso` is the same statement for the `ℕ`-indexed right derived functors.

Here `moduleGlobalSections X` is global sections as a functor to modules over `Γ(X, ⊤)`, and `sectionsRestrictionIsoTop` identifies global sections upstairs, with restricted scalars, with global sections of the pushforward. On applying `f_*` to an injective resolution, the terms have acyclic global sections and the homology modules are the higher direct images, which are quasi-coherent, hence acyclic for global sections on the affine target (`rightAcyclic_moduleGlobalSections`). So global sections preserve the relevant homology (`preservesLeftHomology_pushforward_injectiveResolution`), which gives the comparison of the right derived functor of the composite with global sections of the higher direct image. No spectral sequence is used. In negative degrees both sides vanish.

The composition lemma `rightDerivedCompNatIso`, `E ⋙ F.rightDerived n ⋙ G ≅ E ⋙ (F ⋙ G).rightDerived n`, needs homology preservation by `G` only on the degree-`n` short complexes of the images under `F` of the chosen injective resolutions of the objects `E.obj X`, not on every complex.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XK](https://stacks.math.columbia.edu/tag/01XK) | `cohomologyIsoGlobalSectionsRightDerivedPushforward` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.4.14 | `cohomologyIsoGlobalSectionsRightDerivedPushforward` | affine base, Z=point |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineCohomologyVanishing/AffineBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
