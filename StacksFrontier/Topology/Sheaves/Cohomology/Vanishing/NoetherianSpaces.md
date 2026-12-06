# Cohomology of a Noetherian space above its dimension, via soberification

Module `StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.NoetherianSpaces`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Cohomology of an abelian sheaf is Mathlib's `Sheaf.H`, the Ext groups out of the constant sheaf ℤ on the site of opens, and vanishing is stated as `Subsingleton`. The file reduces vanishing on a Noetherian space X to vanishing on its soberification, a spectral space with the same opens and the same dimension.

## Main definitions and results

- `soberificationOpensOrderIso`: the order isomorphism between the opens of `Soberification X` and those of X, V ↦ c⁻¹(V) for the canonical map c.
- `spectralSpace_soberification`: if X is Noetherian, its soberification is spectral. `topologicalKrullDim_soberification`: the soberification has the same topological Krull dimension as X.
- For spaces X and Y and an order isomorphism e between their lattices of opens: `isDenseSubsite_of_opensOrderIso` (e is a dense subsite for the open-cover topologies), `hasSheafify_of_opensOrderIso` (sheafification of abelian presheaves transports), `sheafEquivOfOpensOrderIso` (the induced equivalence of categories of abelian sheaves) and `constantSheafIsoOfOpensOrderIso` (that equivalence carries a constant sheaf to the constant sheaf).
- For abelian categories: `subsingleton_ext_of_iso_source` and `subsingleton_ext_of_iso_target` (vanishing of Ext^n(A, B) depends only on A and B up to isomorphism); `isLocalizedEquivalence_mapHomologicalComplex_of_equivalence` (an additive equivalence, applied to cochain complexes, is a localized equivalence for the quasi-isomorphisms); `extEquivOfEquivalence` (the induced bijection Ext^n(A, B) ≃ Ext^n(E A, E B), Ext universes free on both sides); `subsingleton_ext_of_equivalence`.
- `subsingleton_sheafCohomology_of_soberification`: if H^p(G) = 0 for every abelian sheaf G on `Soberification X`, then H^p(X, F) = 0 for every abelian sheaf F on X. The sheaf equivalence carries the constant sheaf ℤ to the constant sheaf ℤ, so Ext out of it is transported.
- `subsingleton_sheafCohomology_of_noetherianSpace`: if X is Noetherian with topological Krull dimension at most d ∈ ℕ, then H^p(X, F) = 0 for every abelian sheaf F and every p > d.

## Watch for

`subsingleton_sheafCohomology_of_noetherianSpace` takes vanishing above the dimension on spectral spaces as a hypothesis `hspectral`, for all spectral spaces in the universe of X, all their abelian sheaves and all degrees above a bound of the dimension; the file does not prove it. Sheafification and Ext data on X and on its soberification are instance arguments, with independent Ext universes. The module docstring also lists the case of dimension zero, which the file does not contain.

## References

The module docstring cites Tag 02UZ, Tag 0A3G and Grothendieck, *Sur quelques points d'algèbre homologique*, Theorem 3.6.5.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 4.2.1 | `soberificationOpensOrderIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Vanishing/NoetherianSpaces.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.CohomologyVanishing.subsingleton_sheafCohomology_of_noetherianSpace_of_dim_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
