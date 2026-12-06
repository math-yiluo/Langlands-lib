# Tor amplitude on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.OnARingedSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, structure sheaf and modules lie in one universe u, with a derived category D(𝒪_X) of any hom universe. `derTensor X` is the derived tensor product ⊗^L on D(𝒪_X), the canonical one of the site of opens (Tag 06YU).

The conditions of Tag 08CG are stated against it. `HasTorAmplitude X E a b` says that Hⁱ(E ⊗^L F) = 0 for every 𝒪_X-module F in degree 0 and every i ∉ [a, b]. `HasFiniteTorDimension X E` asks for some interval. `LocallyHasFiniteTorDimension X E` asks for opens U_i covering X, indexed by a type in universe u, with each E|_{U_i} of finite Tor dimension; the interval may depend on i, and derived categories of all open subspaces are instance arguments.

Local instances restate the derived category at the spelling `derTensor` uses (`hasDerivedCategoryModules`) and make restriction to an open exact (`restrictModules_preservesFiniteLimits`, `restrictModules_preservesFiniteColimits`).

The module docstring also announces a fourth condition of Tag 08CG and local approximations of perfect complexes, which the file does not hold.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CG](https://stacks.math.columbia.edu/tag/08CG) | `HasTorAmplitude` | tor amplitude in an interval, at the derived tensor product of Tag 06YU |
| [08CG](https://stacks.math.columbia.edu/tag/08CG) | `HasFiniteTorDimension` | finite tor dimension, at the derived tensor product of Tag 06YU |
| [08CG](https://stacks.math.columbia.edu/tag/08CG) | `LocallyHasFiniteTorDimension` | locally finite tor dimension, at the Tag 06YU tensor on each open subspace |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 6.2 | `derTensor` | ringed space ⊗^L |
| SGA | 4 XVII 4.1.7 | `derTensor` | (i), ringed space |
| SGA | 6 I 5.2 | `HasTorAmplitude` | Tor-amp(F) ⊂ [m,n] |
| SGA | 4½ Rapport 4.5 | `HasTorAmplitude` | sheaf tor-dimension ≤ r |
| SGA | 4 XVII 4.1.9 | `HasTorAmplitude` | ringed space, (i) |
| SGA | 6 I 5.2 | `HasFiniteTorDimension` | finite flat amplitude |
| SGA | 4½ Rapport 4.5 | `HasFiniteTorDimension` | sheaf case, finite |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/OnARingedSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 7 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.TorAmplitude.HasTorDimensionLE`, `Stacks.Cohomology.TorAmplitude.epi_homologyFunctor_map_Q_map`, `Stacks.Cohomology.TorAmplitude.exists_local_derived_approximation_of_isPerfectComplex`, `Stacks.Cohomology.TorAmplitude.exists_local_derived_approximation_of_model`, `Stacks.Cohomology.TorAmplitude.hasTorDimensionLE_iff`, `Stacks.Cohomology.TorAmplitude.isIso_homologyFunctor_map_Q_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
