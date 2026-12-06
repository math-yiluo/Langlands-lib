# Stabilization of truncation towers after bounded derived pushforward

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.PushforwardBoundedCohomologicalDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file shows that the derived direct image `Rf_*` of a morphism of ringed topoi presented by a morphism of sites, with cohomological dimension at most `N` on a weak Serre class `A`, carries the tower of truncations from below of an object of `D_A(O)` to a tower whose transition maps are isomorphisms on cohomology in high degrees.

## Main results

`isIso_homology_derivedPushforward_truncGETower_succ` takes `f : RingedToposSiteHom X Y` whose underlying functor is a morphism of sites (`hmos`), with the three universes of both ringed topoi equal, a weak Serre class `A` of `O`-modules, and an integer `N` with `Hᵖ(Rf_*(F[0])) = 0` for every `p > N` and every `F` in `A`. For `K` with all cohomology in `A`, the map `Rf_*(τ_{≥ -(k+1)}K) ⟶ Rf_*(τ_{≥ -k}K)` is an isomorphism on `Hʲ` for every `j ≥ N - k`.

It is the case `R = Rf_*` of `isIso_homologyMap_map_truncGETower_succ`, which holds for any triangulated functor `R` of derived categories and any class `P` closed under isomorphisms and containing the zero objects, provided `R` sends each `M` in `P` placed in degree `n` into degrees `≤ n + N`. That proof uses the triangle `τ_{< -k}E ⟶ E ⟶ τ_{≥ -k}E` for `E = τ_{≥ -(k+1)}K`: its first term is `H^{-(k+1)}(K)` placed in one degree, so its image lies in degrees `≤ N - k - 1` and the long exact sequence gives the isomorphism.

The hypothesis on `R` is supplied for `Rf_*` by `isLE_derivedPushforward_singleFunctor_obj`, from the degree-zero case and the shift by `isLE_map_singleFunctor_obj_of_isLE_zero`; the degree-zero case uses that `Rf_*` of a sheaf lives in degrees `≥ 0`, through the adjunction `Lf^* ⊣ Rf_*`. Further results: `isLE_map_obj_of_bounded` (an object in degrees `[a, b]` with cohomology in `P` goes to degrees `≤ b + N`, by induction on `b - a`), `derivedCategoryB_truncGE_mem` and `truncGETower_obj_mem_plus` (truncations from below stay in `D_A`, and are in `D⁺_A`), and `isEventuallyConstantTo_of_isIso_succ` (an `ℕ`-indexed inverse system whose transitions past `n₀` are isomorphisms is eventually constant at `n₀`).

## Watch for

The hypotheses of the two Olsson–Laszlo situations and the condition that `Rᵖf_*` carries `A` into `A'` are declared in a `variable` block but are hypotheses of no result here. The module docstring announces Stacks 0D6U itself (`Rf_*` carries `D_A(O)` into `D_{A'}(O')`, and the comparison `Hʲ(Rf_*K) ⟶ Hʲ(Rf_*(τ_{≥ -n}K))` is an isomorphism for `j ≥ N - n`) and the presented derived limits used for it; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/PushforwardBoundedCohomologicalDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 11 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.OlssonLaszlo.derivedCategoryBPlus_derivedPushforward_truncGETower`, `Stacks.Cohomology.OlssonLaszlo.derivedCategoryB_derivedPushforward_obj`, `Stacks.Cohomology.OlssonLaszlo.derivedCategoryB_of_presented_derivedLimit`, `Stacks.Cohomology.OlssonLaszlo.exists_presented_derivedLimit_map`, `Stacks.Cohomology.OlssonLaszlo.isEventuallyConstantTo_homology_derivedPushforward_truncGETower`, `Stacks.Cohomology.OlssonLaszlo.isIso_homology_derivedPushforward_truncGEπ`, `Stacks.Cohomology.OlssonLaszlo.sourceSituation`, `Stacks.Cohomology.OlssonLaszlo.targetSituation`, `Stacks.Cohomology.OlssonLaszlo.truncGETower_presentation`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
