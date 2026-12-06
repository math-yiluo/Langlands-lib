# Pseudo-coherence in the derived category of a ring

Module `StacksFrontier.Algebra.Homology.PseudoCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a ring, not necessarily commutative, and let `D(R)` be the derived category of modules in the chosen universe. An object `K` is `m`-pseudo-coherent (`IsPseudoCoherentFrom K m`) if some bounded finite free complex `E` has a map `Q(E) ⟶ K` inducing cohomology isomorphisms in degrees greater than `m` and an epimorphism in degree `m`. Pseudo-coherence (`IsPseudoCoherent`) instead means that `K` is represented by a bounded-above finite free complex, which need not be bounded below. No equivalence with having the approximation for all integers `m` is proved here. The module versions place the module in degree zero.

`IsPseudoCoherentFrom.ofIso` transports the property across an isomorphism. By shifting the approximating complex and using the comparison between cohomology in degree `i` after shift `n` and degree `n+i` before the shift, `IsPseudoCoherentFrom.shift` proves that `K⟦n⟧` is `(m-n)`-pseudo-coherent. The file also has bookkeeping lemmas on the supports and finiteness of the approximating complexes (`IsBoundedFiniteFree.shift`, `isBoundedFiniteFree_iff_exists_window`) and the comparison `bridgeIso` of the cohomology of `Q(E)` with that of `E`. These are the library's own definitions; modules range over `ModuleCat.{v} R`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [064Q](https://stacks.math.columbia.edu/tag/064Q) | `IsPseudoCoherentFrom` | (1) |
| [064Q](https://stacks.math.columbia.edu/tag/064Q) | `IsPseudoCoherent` | (2) |
| [064Q](https://stacks.math.columbia.edu/tag/064Q) | `IsModulePseudoCoherentFrom` | (3) |
| [064Q](https://stacks.math.columbia.edu/tag/064Q) | `IsModulePseudoCoherent` | (4) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 II 2.3.2 | `IsPseudoCoherentFrom` |  |
| SGA | 6 I 2.5 | `IsPseudoCoherentFrom.shift` | a), bounded clause |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/PseudoCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
