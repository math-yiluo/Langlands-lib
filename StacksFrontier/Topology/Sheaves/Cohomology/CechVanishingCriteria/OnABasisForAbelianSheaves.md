# Čech vanishing on a basis for abelian sheaves

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechVanishingCriteria.OnABasisForAbelianSheaves`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space in universe u, with `HasSheafify` for sheaves of abelian groups on X. The file specializes the vanishing criterion of Tag 01EW, proved in `OnABasis` for a general coefficient functor T, to abelian sheaves with T the identity functor `toSelf X`.

- `cechAcyclicInjectives_id`: abelian sheaves are admissible coefficients, `CechAcyclicInjectives (toSelf X)`: an injective abelian sheaf has vanishing positive-degree Čech cohomology for every family of opens (Tag 09SZ, through `isZero_cechComplex_homology_of_injective`).
- `isZero_rightDerived_sections_of_cech_isZero_on_basis` (Tag 01EW for abelian sheaves): let B be a basis of opens and Cov a collection of open covers whose unions, members and finite intersections of members lie in B, such that every cover of a member of B is refined by a cover in Cov with the same union, and such that the positive-degree Čech cohomology of the abelian sheaf F vanishes for every cover in Cov. Then the n-th right derived functor of sections over V, `abSections V`, vanishes on F for every V ∈ B and n > 0.
- `cechToCohomologyOnBasis`: the same conclusion for Mathlib's `Sheaf.H'`, i.e. the property `CechToCohomologyOnBasis X`, which therefore holds for every such space.

The second result is `isZero_Hobj_of_cech_isZero_on_basis` at T = 𝟭, with the instance `WEqualsLocallyBijective` supplied by `abelianSheafWEqualsLocallyBijective`, since Mathlib's instance needs the coefficient universe to be that of the site. The third moves it to `Sheaf.H'` along `nonempty_H'functor_iso_rightDerived`.

The module docstring lists two further consequences, a vanishing of `Sheaf.H'` on colimits of injectives and the colimit comparison of Tag 01FF for abelian sheaves; the file holds neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechVanishingCriteria/OnABasisForAbelianSheaves.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.AbelianBasis.isIso_colimit_post_H'functor_of_isCompact'`, `Stacks.Cohomology.AbelianBasis.isZero_H'_succ_colimit_of_injective'`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
