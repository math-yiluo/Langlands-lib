# Pushforward of a sheaf of rings along a continuous map

Module `StacksFrontier.Topology.Sheaves.Functors.Module.SheafAdjunctionOverPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a continuous map of topological spaces. `opensMap f` is the functor V ↦ f⁻¹V from the opens of Y to the opens of X, that is Mathlib's `Opens.map f`. `pushforwardSheafRing f` is the pushforward functor from sheaves of rings on X to sheaves of rings on Y, (f_*𝒪)(V) = 𝒪(f⁻¹V): Mathlib's pushforward of sheaves along the continuous functor `opensMap f` for the open-cover topologies. `pushOfRing f 𝒪` is its value f_*𝒪 at a sheaf of rings 𝒪 on X.

The rings are `RingCat`-valued, so not assumed commutative, and the spaces and rings live in one universe. The module docstring announces the pushforward of sheaves of 𝒪-modules, a left adjoint of it and the adjunction between them; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 III 1.9.1 | `opensMap` |  |
| SGA | 4 IV 4.1.1 | `opensMap` | the functor f^{-1} |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Functors/Module/SheafAdjunctionOverPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `canonicalRingHom`, `morPullbackEquivMorPushforward`, `mor_pullback_equiv_mor_pushforward`, `pullbackPushforwardAdjunction008Z`, `pullback_pushforward_adjunction`, `pushforwardModule`, `tensorPullbackModule`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 11 others belong to declarations left out.
