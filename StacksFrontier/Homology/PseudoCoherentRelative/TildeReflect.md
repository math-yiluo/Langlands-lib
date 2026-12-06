# Reading a strictly perfect affine approximation back to modules

Module `StacksFrontier.Homology.PseudoCoherentRelative.TildeReflect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be a commutative ring and `M` a complex of S-modules. `isPseudoCoherentFrom_of_strictlyPerfect_approximation`: if the associated complex `tildeComplex M` on `Spec S` receives a map `β` from a strictly perfect complex `P` that is an isomorphism on cohomology above m and an epimorphism in degree m, then `M` is m-pseudo-coherent over S.

## Proof

Each term of `P` is a direct summand of a finite free module, hence N^~ for a finite projective S-module N (`exists_finiteProjective_tilde_of_isDirectSummandOfFiniteFree`, affine case of Stacks 0BCI); so it is quasi-coherent (`isIso_fromTildeΓ_of_isDirectSummandOfFiniteFree`) with finite projective global sections (`finite_and_projective_moduleSpecΓ_of_isDirectSummandOfFiniteFree`), and `tildeGammaComplexIso` identifies `P` with the complex associated to its complex of global sections Γ(P). Γ(P) is bounded above with finite projective terms, hence pseudo-coherent by Stacks 064U (`isPseudoCoherent_moduleSpecΓ_of_isStrictlyPerfect`, through `isPseudoCoherent_of_isStrictlyLE_finiteProjective`). Fullness of M ↦ M^~ gives a chain map Γ(P) → M lifting `β` (`exists_hom_moduleSpecΓ_of_strictlyPerfect_approximation`), and exactness reflects the cohomology conditions. `IsPseudoCoherentFrom.comp` then transports m-pseudo-coherence along it.

General lemmas used: `Functor.FullyFaithful.mapHomologicalComplex` (a fully faithful functor is fully faithful on complexes), `Functor.epi_of_epi_map_of_faithful` (a faithful functor reflects epimorphisms), and `isIso_homologyMap_of_mapHomologicalComplex`, `epi_homologyMap_of_mapHomologicalComplex` (an exact fully faithful, resp. faithful, functor reflects the two cohomology conditions). The instance `additive_moduleSpecΓFunctor` records that global sections are additive.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 I 6.2 | `Functor.epi_of_epi_map_of_faithful` | (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherentRelative/TildeReflect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
