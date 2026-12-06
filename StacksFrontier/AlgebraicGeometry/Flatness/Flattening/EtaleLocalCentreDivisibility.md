# A global centre dominating finitely many étale-local centres by local divisibility

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.EtaleLocalCentreDivisibility`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.EtaleCentre.IdealSheafLocallyDvd I J` says that I locally divides J: every point has an open neighbourhood V and an ideal sheaf K on V with J|_V = I|_V · K. It follows from I ∣ J (`idealSheafLocallyDvd_of_dvd`), is stable under ⊔ in J (`idealSheafLocallyDvd_sup`), can be checked on an open cover (`idealSheafLocallyDvd_of_openCover`), and, for e : T → S with S affine, survives replacing a centre I on S by I·K in J ∣ I.comap e (`idealSheafLocallyDvd_comap_mul_right`).

`Stacks.EtaleCentre.exists_global_center_locallyDvd` is the centre of step 4 of the proof of Tag 0814. Let S be quasi-compact and quasi-separated, U ⊆ S a quasi-compact open, and e_i : S_i → S finitely many étale, quasi-compact morphisms, each S_i carrying an ideal sheaf I_i whose closed subscheme is of finite presentation and whose support is disjoint from e_i⁻¹(U). Then there is an ideal sheaf I on S, of finite presentation and with support disjoint from U, such that I_i locally divides the inverse image of I on each S_i. The conclusion is local: I.comap e_i is not asserted to be a multiple of I_i globally.

The proof builds up from the affine case. `exists_affine_etale_ideal_center_global` globalizes Tag 0813 (the imported `exists_ideal_map_eq_mul_after_localization`) over an affine étale source T → S: for a ∈ Γ(S, ⊤) and a finitely generated J ⊆ Γ(T, ⊤) whose radical contains the image of a, it takes a product over a finite cover of Spec Γ(T, ⊤) to get one finitely generated I with a ∈ √I that factors as J times a finitely generated ideal near every prime. Disjointness of a basic open from a support is radical membership (`mem_radical_of_disjoint_basicOpen_support`, `disjoint_basicOpen_support_of_mem_radical`), and `idealSheaf_factorization_on_basicOpen` turns the ring factorization into one of ideal sheaves on a basic open; this gives `exists_affine_etale_locallyDvd_center_basicOpen`. Covering U by finitely many basic opens and taking ⊔ gives `exists_affine_etale_locallyDvd_center`; products over the family and over affine covers of the sources give `exists_affine_etale_family_locallyDvd_center`, `exists_etale_locallyDvd_center_of_isAffine_base` and `exists_etale_family_locallyDvd_center_of_isAffine_base`. For general S, `exists_center_on_affine_open` works on each affine open of a finite cover, the centres are extended to S by `Stacks.Blowup.exists_idealSheafData_comap_eq`, and their product is I. Finite presentation of the centres that occur is kept by `finitePresentation_ofIdealTop_of_fg`, `finitePresentation_sup_subschemeι` and `finitePresentation_prod_subschemeι`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/EtaleLocalCentreDivisibility.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 24 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.EtaleCentre.idealSheafLocallyDvd_mul_right`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
