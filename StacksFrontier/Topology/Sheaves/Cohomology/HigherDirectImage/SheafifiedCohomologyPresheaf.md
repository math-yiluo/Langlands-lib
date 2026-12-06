# Higher direct images from cohomology on inverse images

Module `StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces in `RingedSpace.{u, u}`. The functor `cohFunctor` of an imported file (Tag 072W) sends a sheaf of 𝒪_X-modules ℱ to the presheaf of 𝒪_Y-modules V ↦ ℱ(f⁻¹V); its n-th right derived functor, computed with injective resolutions, gives the cohomology presheaf of ℱ on the inverse images f⁻¹V. The file identifies its values and its sheafification, and does the same for bounded below complexes (Tag 01E4).

## Main results

- `preimageCohomologyPresheaf_evaluation_iso`: the value at V of Rⁿ(cohFunctor)(ℱ), as an abelian group, is naturally isomorphic to Hⁿ(f⁻¹V, ℱ) (`Hfunctor`).
- `higherDirectImage_iso_sheafify_preimageCohomology`: Rⁿf_*, in the derived-category convention (`rightDerivedPlus n` of `modulePushforward f`), is naturally isomorphic to Rⁿ(cohFunctor) followed by sheafification.
- `preimageHypercohomologyPresheaf f K i` is the presheaf Hⁱ(R(f_* ⋙ forget)(K)) for K in D⁺(𝒪_X). `preimageHypercohomologyPresheaf_evaluation_iso` identifies its value at V with Hⁱ(RΓ(f⁻¹V, K)), naturally in K, and `derivedPushforwardPlus_homology_iso_sheafify_preimageHypercohomology` identifies ℋⁱ(Rf_*K) with its sheafification.

The proofs rest on general facts about abelian categories. An exact functor G commutes with ordinary right derived functors (`rightDerivedPostcomposeIso`: RⁿF ⋙ G ≅ Rⁿ(F ⋙ G), for G preserving homology and injective resolutions in the source) and with cohomology of total right derived functors on D⁺ (`postcomposeHomologyIso`: Hⁱ ∘ R(G ∘ F) ≅ G ∘ Hⁱ ∘ RF, with enough injectives; `rightDerivedPlusPostcomposeIso` is the form on objects in degree 0, for G preserving finite limits and colimits). `derivedPlusToStandard` gives Hⁿ(RF(M[0])) ≅ RⁿF(M), natural in M, for n ∈ ℕ. Evaluation at V and sheafification are exact, f_* is isomorphic to f_* ⋙ forget followed by sheafification, and `rightDerivedFunctorPlusNatIsoOfIso` and `rightDerivedPlusNatIsoOfIso` transport derived functors along such an isomorphism.

`derivedPlusToStandard` is built from `derivedPlusToStandardObjOfResolution`, computed through a given injective resolution I of M. `resolutionDerivedIso` identifies M[0] in D⁺(A) with I extended by zero to a ℤ-indexed complex (`resolutionCochainPlus`, via the quasi-isomorphism `resolutionSingleHom`), and `extendedHomologyIso` compares the cohomology of F applied to that extension with the cohomology of F(I), using `derivedMapExtendIso` (F commutes with extension by zero). `derivedPlusToStandardObj` uses the chosen resolution; naturality is proved for arbitrary resolutions of source and target.

## Watch for

The module docstring also announces that the restriction maps of both presheaves are the restriction maps in cohomology, a restriction map on hypercohomology, and the independence of `derivedPlusToStandardObjOfResolution` from the resolution; the file contains none of these.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01E4](https://stacks.math.columbia.edu/tag/01E4) | `preimageCohomologyPresheaf_evaluation_iso` | values on opens |
| [01E4](https://stacks.math.columbia.edu/tag/01E4) | `higherDirectImage_iso_sheafify_preimageCohomology` | associated sheaf |
| [01E4](https://stacks.math.columbia.edu/tag/01E4) | `preimageHypercohomologyPresheaf_evaluation_iso` | bounded below values on opens |
| [01E4](https://stacks.math.columbia.edu/tag/01E4) | `derivedPushforwardPlus_homology_iso_sheafify_preimageHypercohomology` | bounded below associated sheaf |
| [01E2](https://stacks.math.columbia.edu/tag/01E2) | `Hrestrict` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.4.3 | `derivedPushforwardPlus_homology_iso_sheafify_preimageHypercohomology` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/SheafifiedCohomologyPresheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 71 declarations of the source file 46 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
