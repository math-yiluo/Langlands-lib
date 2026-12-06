# Relative cohomological bounds and truncating derived pushforward

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.BoundedCohomologicalDimensionPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f be a morphism of ringed sites and A a weak Serre class of source modules, with the standing Olsson–Laszlo bounds on the source and the relative bounds over images of target coverings, and an integer N with `Rᵖf_*F = 0` for p > N and F in A. `isIso_homology_derivedPushforward_truncGEπ_of_relativeSituation` (Tag 0D6W, under an extra hypothesis): if moreover degreewise `f_*` carries K-injective complexes to K-injective complexes, then for K in `D_A` and n : ℕ the map `Hʲ(Rf_*K) ⟶ Hʲ(Rf_*(τ_{≥ -n}K))` is invertible for j ≥ N − n. `isIso_homology_derivedPushforward_truncGEπ_of_relativeSituation_of_flat` supplies that hypothesis when the pullback preserves finite limits.

The local calculation bounds derived sections over an object from the cohomology of single sheaves (`isZero_homology_derivedSectionsOverObject_single`), so one step of the truncation tower is invertible on `Hʲ(U, -)` for large index (`isIso_homologyMap_derivedSectionsOverObject_truncGETower_succ`), and `Hʲ(U, K) ⟶ Hʲ(U, τ_{≥ -m}K)` is invertible for m large (`isIso_homologyMap_derivedSectionsOverObject_truncGEπ`, by the Milnor sequence, given that K is a derived limit of its truncation tower, which Tag 0D6S supplies on the source). `isIso_homology_derivedPushforward_map_iff_w` reduces invertibility on cohomology sheaves of `Rf_*` to local bijectivity of the presheaves `V ↦ Hʲ(V, Rf_*-)`, which is checked on members of the cofinal target coverings, where these presheaves are cohomology over the image objects; the vanishing above N stabilizes the pushed-forward tower.

The docstrings refer to a statement of Tag 0D6W for an arbitrary morphism of ringed sites, `isIso_homology_derivedPushforward_truncGEπ_of_relativeSituation_general`, in a file `BoundedCohomologicalDimensionPushforwardGeneral.lean`; no such file or declaration is present.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/BoundedCohomologicalDimensionPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
