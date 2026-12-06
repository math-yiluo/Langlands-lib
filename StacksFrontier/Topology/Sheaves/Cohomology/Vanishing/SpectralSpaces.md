# Vanishing above the dimension on spectral and Noetherian spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.SpectralSpaces`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Cohomology of an abelian sheaf is Mathlib's `Sheaf.H`, the Ext groups out of the constant sheaf ℤ, with vanishing stated as `Subsingleton`. All spaces, sheaves and Ext groups lie in one universe u.

## Main results

- `subsingleton_sheafH_of_topologicalKrullDim_le` (Tag 0A3G, clause (1)): for d ∈ ℕ, a spectral space Y with topological Krull dimension at most d, and an abelian sheaf G on Y, H^q(Y, G) = 0 for every q > d. The space, its sheafification and its Ext data are explicit arguments of the universally quantified statement.
- `subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le` (Tag 02UZ, Grothendieck's vanishing theorem): if X is a Noetherian space of topological Krull dimension at most d, then H^p(X, F) = 0 for every abelian sheaf F and every p > d. Only sheafification on X is an instance argument.
- `isCohomologyTransport_of_topologicalKrullDim_eq`: let X be a spectral space of dimension exactly d ≥ 1, and suppose that cohomology vanishes above d − 1 on every spectral space of dimension at most d − 1. Then every abelian sheaf F on X satisfies `IsCohomologyTransport F d`: a class in H^d(U, F) over a quasi-compact open U dies on U ∩ V for some quasi-compact open V ⊇ X ∖ U.
- `isStableCompact_specGen_compl_sdiff`: for a quasi-compact open U of a spectral space, the points that specialize into X ∖ U but lie in U form a quasi-compact set stable under generalization.
- `subsingleton_sheafH_of_isEmpty`: on an empty space, cohomology vanishes in positive degrees.

## Proofs

The transport property: the set K of points that specialize into X ∖ U but lie in U is a spectral space of dimension at most d − 1 (`topologicalKrullDim_specGen_sdiff_lt`), so H^d(K, F|_K) = 0 by the hypothesis. For a quasi-compact K stable under generalization, H^d(K, F|_K) is the colimit of H^d over the open neighbourhoods of K (the comparison of Tag 09V3), so the class dies on an open W ⊇ K. A quasi-compact open between K and W (Tag 0A31) and `exists_isCompact_sup_eq_top_inf_le` produce V.

Clause (1) is proved by strong induction on d: an empty space is profinite; dimension 0 is `cohomology_subsingleton_of_topologicalKrullDim_eq_zero`; in dimension e ≥ 1 the induction hypothesis gives the transport property, and `subsingleton_sheafH_of_isCohomologyTransport` concludes. Grothendieck's theorem is `subsingleton_sheafCohomology_of_noetherianSpace` with clause (1) supplied for the soberification, sheafification there transported along the isomorphism of lattices of opens.

## Watch for

The module docstring also announces a version of clause (1) with instance arguments, the surjectivity of H^d(X, F) → H^d(U, F), and vanishing on the spectrum of a ring of Krull dimension at most d; the file holds none of them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A3G](https://stacks.math.columbia.edu/tag/0A3G) | `subsingleton_sheafH_of_topologicalKrullDim_le` | clause (1): on a spectral space, sheaf cohomology vanishes above the dimension |
| [02UZ](https://stacks.math.columbia.edu/tag/02UZ) | `subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Vanishing/SpectralSpaces.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 9 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.CohomologyVanishing.isCohomologyTransport_of_topologicalKrullDim_eq_zero`, `Stacks.CohomologyVanishing.not_discreteTopology_primeSpectrum_int`, `Stacks.CohomologyVanishing.subsingleton_sheafH'_bot`, `Stacks.CohomologyVanishing.subsingleton_sheafH_above_topologicalKrullDim`, `Stacks.CohomologyVanishing.subsingleton_sheafH_primeSpectrum_of_krullDimLE`, `Stacks.CohomologyVanishing.surjective_cohomologyPresheaf_map_top_of_topologicalKrullDim_le`, `Stacks.CohomologyVanishing.topologicalKrullDim_primeSpectrum_int`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
