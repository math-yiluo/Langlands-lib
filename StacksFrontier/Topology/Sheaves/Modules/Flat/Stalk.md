# Flatness of a sheaf of modules on stalks

Module `StacksFrontier.Topology.Sheaves.Modules.Flat.Stalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of commutative rings on a topological space X and F a sheaf of modules over it. Flatness is `AlgebraicGeometry.SheafOfModules.IsFlat`: the functor G ↦ G ⊗_O F of the library's sheafified tensor product is exact.

`isFlat_iff_stalk_flat` proves that F is flat exactly when every stalk Fₓ is a flat module over Oₓ (Tag 05NE). It goes through `sheafTensorRight_exact_iff_preservesMonomorphisms`: F is flat exactly when − ⊗_O F preserves monomorphisms. This holds because the tensor functor always preserves zero morphisms and finite colimits, hence is additive and right exact, and preserving monomorphisms then gives preservation of homology and of finite limits. The stalkwise criterion is then the library's statement for modules on the ringed space built from O.

Local instances provide sheafification of abelian presheaves on the opens of X. The space, the rings and the modules lie in one universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05NE](https://stacks.math.columbia.edu/tag/05NE) | `isFlat_iff_stalk_flat` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/Flat/Stalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
