# Cohomology of a spectral space above its dimension

Module `StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.AboveTheDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Cohomology of an abelian sheaf F on X is Mathlib's `Sheaf.H F q` = Ext^q(ℤ, F), over an open U the value of `F.cohomologyPresheaf q`; vanishing is stated as `Subsingleton`. Sheafification and Ext are instance arguments.

## Main results

- `cohomology_subsingleton_of_isProfiniteStacks` (Tag 0A3F): on a profinite space, H^q(X, F) = 0 for every abelian sheaf F and q > 0. Global sections preserve epimorphisms there (lifts glue along finite disjoint clopen covers), so the constant sheaf ℤ, image of the projective group ℤ (`intProjective`) under a left adjoint of global sections, is projective.
- `isProfiniteStacks_of_topologicalKrullDim_eq_zero`: a spectral space of Krull dimension 0 is profinite, its quasi-compact opens being closed. With the previous result this gives `cohomology_subsingleton_of_topologicalKrullDim_eq_zero`, clause (1) of Tag 0A3G for d = 0.
- `cohomology_subsingleton_of_surjective_top_restrictions`: let X be spectral and F an abelian sheaf. If H^d(X, F) → H^d(U, F) is surjective for every quasi-compact open U, then H^q(U, F) = 0 for every q > d and every quasi-compact open U. No dimension hypothesis enters. By induction on q: a positive-degree class is locally zero (Tag 01FW), and a finite trivializing cover by quasi-compact opens is merged two at a time by Mayer–Vietoris, using surjectivity in degree q − 1.
- `IsCohomologyTransport F d` is a property, not a theorem: every ξ ∈ H^d(U, F), U a quasi-compact open, restricts to 0 on U ∩ V for some quasi-compact open V ⊇ X ∖ U. `surjective_cohomologyPresheaf_map_top_of_isCohomologyTransport` derives from it the surjectivity of H^d(X, F) → H^d(U, F), gluing ξ and 0 along X = U ∪ V; this step does not need X spectral. `cohomology_subsingleton_of_isCohomologyTransport` and `subsingleton_sheafH_of_isCohomologyTransport` then give H^q(U, F) = 0 and H^q(X, F) = 0 for q > d.
- `topologicalKrullDim_specGen_sdiff_lt`: if X is spectral of Krull dimension d ∈ ℕ and E ⊆ X is constructible, the subspace of points that specialize into E but do not lie in E has dimension < d.
- `exists_isCompact_sup_eq_top_inf_le`: for quasi-compact opens U, V of a spectral space with V containing the points that specialize into X ∖ U but lie in U, some quasi-compact open O has U ∪ O = X and U ∩ O ⊆ V; it is not used above.

## Watch for

The results from surjectivity or from `IsCohomologyTransport` take sheaves and Ext groups in the universe of X; the others allow any universes. For d > 0 the file proves clause (1) of Tag 0A3G only under `IsCohomologyTransport`. The module docstring cites other files and declarations for the rest of Tag 0A3G and for Tag 0A3D; some of them, such as those for clause (3), are not in this library.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A3F](https://stacks.math.columbia.edu/tag/0A3F) | `cohomology_subsingleton_of_isProfiniteStacks` | sheaf cohomology as Ext out of the constant sheaf |
| [0A3G](https://stacks.math.columbia.edu/tag/0A3G) | `cohomology_subsingleton_of_topologicalKrullDim_eq_zero` | clause (1) for dimension zero |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Vanishing/AboveTheDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 20 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.CohomologyVanishing.dimension_eq_nat_or_isEmpty`, `Stacks.CohomologyVanishing.subsingleton_cohomology_primeSpectrum_zmod_six`, `Stacks.CohomologyVanishing.topologicalKrullDim_primeSpectrum_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
