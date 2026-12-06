# Exactness of extension by zero of modules

Module `StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZeroExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, 𝒪 a sheaf of rings on X (valued in `RingCat`), U an open subset with inclusion j, and j_!, j^*, j_* the extension by zero, restriction and pushforward of sheaves of modules from `ExtensionByZeroModules` (`jShriek`, `jStar`, `jPush`), all in one universe u. The file proves that j_! and j^* are exact.

## Main results

- `TopCat.Presheaf.mono_stalkFunctor_map_of_mono_whiskerLeft`: for presheaves on X with values in a category with colimits and morphisms in universe u, a morphism φ is a monomorphism on the stalk at j(u) if its restriction to U is one on the stalk at u. The stalks are identified by `stalkRestrictIso`.
- `SheafOfModules.mono_stalkFunctor_map_of_mono`: a monomorphism of sheaves of modules over a sheaf of rings is a monomorphism on every stalk of the underlying sheaves of abelian groups, since it is injective on sections.
- `mono_jStar_jShriek_map`: j^*j_! preserves monomorphisms, because the unit of j_! ⊣ j^* is invertible. `mono_stalk_jShriek_map`: j_! of a monomorphism is a monomorphism on every stalk; at points of U by the two lemmas above, outside U because the stalk of the source vanishes. The instance `jShriek_preservesMonomorphisms` follows by testing on stalks.
- Instances: j_! preserves colimits of size u and of size 0 (`jShriek_preservesColimitsOfSize`, `jShriek_preservesColimitsOfSizeZero`) as a left adjoint; j^*, j_! and j_* are additive (`jStar_additive`, `jShriek_additive`, `jPush_additive`); j^* preserves finite limits and finite colimits, as a right adjoint of j_! and a left adjoint of j_* (`jStar_preservesFiniteLimits`, `jStar_preservesFiniteColimits`).
- `jShriek_preservesHomology` and `jShriek_preservesFiniteLimits`: since j_! preserves monomorphisms and cokernels, it preserves homology and finite limits.

The module docstring also lists the stalk of j_!F at points of U, the preservation of short exact sequences and lemma forms of the exactness of j^*, which the file does not contain. `jShriek_preservesMonomorphisms` is part of SGA 4 IV 11.3.1.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 11.3.1 | `jShriek_preservesMonomorphisms` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/OpenImmersion/ModuleExtensionByZeroExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 14 are kept. The 4 left out are not needed by the results for which the extract is made: `ExtensionByZeroModules.preservesFiniteColimits_jStar`, `ExtensionByZeroModules.preservesFiniteLimits_jStar`, `ExtensionByZeroModules.shortExact_map_jShriek`, `ExtensionByZeroModules.stalkJShriekIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
