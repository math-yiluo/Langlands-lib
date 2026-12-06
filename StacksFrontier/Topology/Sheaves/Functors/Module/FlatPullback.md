# Pushforward along a flat morphism preserves injective modules

Module `StacksFrontier.Topology.Sheaves.Functors.Module.FlatPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces whose spaces and structure sheaves lie in one universe, flat in the sense of `AlgebraicGeometry.IsFlat` (every stalk map 𝒪_{Y,f(x)} → 𝒪_{X,x} is flat). `modulePushforward_preservesInjectiveObjects` (Tag 02N5) proves that f_* carries injective 𝒪_X-modules to injective 𝒪_Y-modules.

The left adjoint f^* of f_* preserves finite colimits, and finite limits by `preservesFiniteLimits_modulePullback_of_isFlat`, proved stalkwise in another file; a functor with an exact left adjoint preserves injective objects.

The module docstring also announces the exactness of f^* (Tag 02N4) and a lemma on flatness across a square of ring isomorphisms; the file holds neither, and uses the finite-limit statement from elsewhere.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02N5](https://stacks.math.columbia.edu/tag/02N5) | `modulePushforward_preservesInjectiveObjects` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Functors/Module/FlatPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `RingHom.Flat.of_ringEquiv_square`, `RingedSpaceModuleAdjunction.exactFunctor_modulePullback_of_isFlat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
