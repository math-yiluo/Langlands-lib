# Restriction of modules to an open subspace and its left adjoint

Module `StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space given as a `SheafedSpace RingCat.{u}` (its structure sheaf need not be commutative) and U an open subset. `jFun X U` is the image functor from the opens of U to the opens of X, continuous by the instance `instContinuousJFun`. `OXSh X` is the structure sheaf 𝒪 as a sheaf of rings, `OUSh X U` is 𝒪|_U, its pushforward along `jFun X U`, and `phiSh X U` is the identity comparison 𝒪|_U ⟶ j^{-1}𝒪.

`restMod X U` is restriction j^{-1} : Mod(𝒪) ⥤ Mod(𝒪|_U), the pushforward of sheaves of modules along `phiSh`. `jShriek00A7 X U` is Mathlib's `SheafOfModules.pullback` along `phiSh`, a chosen left adjoint, and `jShriekAdjunction` is the adjunction `jShriek00A7 X U ⊣ restMod X U`, true by that choice.

`jShriek00A7` is not defined as the extension by zero, nor identified with it; its docstring cites Tag 00A4 for the extension by zero. The module docstring lists presheaf-level versions, not in the file, and refers to a module `ModuleExtensionByZeroExplicit`, not in this library.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.1 | `OXSh` | partial |
| SGA | 4 Vbis 4.2.0 | `OXSh` | partial |
| SGA | 4 III 1.9.2 | `instContinuousJFun` |  |
| SGA | 4 III 2.7 | `instContinuousJFun` | continuity of Φ |
| SGA | 4 IV 14.1 | `OUSh` | special case |
| SGA | 4 IV 11.2.2 | `restMod` | special case |
| SGA | 2 I 1.7 | `jShriek00A7` | special case |
| SGA | 4 IV 11.3.1 | `jShriek00A7` | special case |
| SGA | 4 IV 14.2 | `jShriek00A7` |  |
| SGA | 4 XVII 5.1.1 | `jShriek00A7` | partial |
| SGA | 4½ Arcata 6.1 | `jShriek00A7` | partial |
| SGA | 4½ Etat_0 6.2 | `jShriek00A7` | Ringed-space case |
| SGA | 4 IV 11.3.1 | `jShriekAdjunction` | ringed space, open U |
| SGA | 4 XVII 5.1.1 | `jShriekAdjunction` | ringed spaces, modules |
| SGA | 2 I 1.7 | `jShriekAdjunction` | special case |
| SGA | 4 IV 14.2 | `jShriekAdjunction` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/OpenImmersion/ModuleAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 8 are kept. The 7 left out are not needed by the results for which the extract is made: `OUpre`, `OXpre`, `jShriek_adjunctions`, `jpShriek`, `jpShriekAdjunction`, `phiPre`, `restPMod`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 16 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 10 others belong to declarations left out.
