# The derived dual and the map M ⊗^L L^∨ → RSheafHom(L, M) on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedTensorDual`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), with sheafification of abelian sheaves on its opens and `WEqualsLocallyBijective`. The file reads two ringed-site constructions off the site of opens `ringedSite Rc`.

- `derivedDual Rc L`: the dual L^∨ = RSheafHom(L, 𝒪_X) of an object L of D(𝒪_X), the derived internal Hom into 𝒪_X in degree zero.
- `derivedTensorDualToSheafHom Rc L M` (Tag 08I1): assuming moreover an additive tensor product of 𝒪_X-modules and total tensor complexes for all pairs of complexes, the canonical map M ⊗^L L^∨ → RSheafHom(L, M), for the derived tensor product `canonicalDerivedTensorProduct`.
- `derivedTensorDualToSheafHom_eq_composition`: by definition (`rfl`), this map is the derived composition morphism RSheafHom(𝒪_X, M) ⊗^L RSheafHom(L, 𝒪_X) → RSheafHom(L, M) at middle object 𝒪_X, preceded by the identification of M with RSheafHom(𝒪_X, M) (`RingedSite.derivedStructureSheafHomIso`).

The module docstring also describes the map induced on H⁰(X, −) and the functoriality of both maps in M; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08I1](https://stacks.math.columbia.edu/tag/08I1) | `derivedTensorDualToSheafHom` | the canonical map |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorDual.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedDual_eq`, `Stacks.SheafOfModules.derivedTensorDualGlobalSectionsMap`, `Stacks.SheafOfModules.derivedTensorDualGlobalSectionsMap_apply`, `Stacks.SheafOfModules.derivedTensorDualSectionsMap`, `Stacks.SheafOfModules.derivedTensorDualSections_naturality`, `Stacks.SheafOfModules.derivedTensorDualToSheafHom_naturality`, `Stacks.SheafOfModules.derivedTensorDualToSheafHom_naturality_tensorMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
