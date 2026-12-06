# Quasi-isomorphism invariance of the internal Hom complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.QuasiIsoInvariance`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For quasi-isomorphisms l : L' ⟶ L and i : I' ⟶ I with I' and I K-injective, `homMap_quasiIso` (Tag 0A95) proves that `homMap l i` : SheafHom(L, I') ⟶ SheafHom(L', I) is a quasi-isomorphism. Over a site object, the sections comparison identifies it with the action on ordinary Hom complexes of restrictions. Restriction preserves the necessary quasi-isomorphisms and K-injectivity, so the ordinary Hom comparison gives a quasi-isomorphism there. Objectwise detection in presheaves and exact sheafification give the conclusion for sheaves.

The theorem is stated for a ringed site `RingedSite.{c, u, u}` whose underlying category is essentially u-small, with sheafification of abelian-group sheaves (and its locally bijective characterization) on the site in universes u and `max c u` and on every slice in universe u. K-injectivity is not required of L' or L.

`quasiIso_of_sheafification_quasiIso` is the step that passes back from presheaves: a morphism of complexes of sheaves of modules is a quasi-isomorphism if the induced morphism of underlying complexes of presheaves of modules is one, via the sheafification counit. It is stated for a site with objects in a universe c and morphisms in u, a sheaf of rings in u and modules in universe `max c u`, with weak sheafification of abelian-group sheaves in `max c u`.

The module docstring also announces the specialisation to a ringed site whose three universes coincide; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A95](https://stacks.math.columbia.edu/tag/0A95) | `homMap_quasiIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/QuasiIsoInvariance.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.homMap_quasiIso_of_collapsed`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
