# Generic points and sobriety

Module `StacksFrontier.Topology.Sober.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Definition and statement

`StacksSober` means that every irreducible closed subset Z has exactly one point `ξ ∈ Z` with `Z = closure({ξ})`. `stacksSober_iff_t0_and_quasiSober` identifies this condition with `T0Space X ∧ QuasiSober X`.

## Proof

Sobriety gives existence of generic points, and applying uniqueness to singleton closures shows that points with equal closures are equal. Conversely, quasi-sobriety supplies a generic point and `T0Space` gives uniqueness from equality of singleton closures.

## Watch for

The module docstring also announces three equivalences with Mathlib's `IsGenericPoint`, `T0Space` and `QuasiSober`, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [004X](https://stacks.math.columbia.edu/tag/004X) | `StacksSober` | sober |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 4.2.1 | `StacksSober` | sober definition |
| SGA | 4 VIII 7.9.3 | `StacksSober` |  |
| EGA | 0 2.1.3 | `stacksSober_iff_t0_and_quasiSober` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sober/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `isGenericPoint_iff`, `kolmogorov_iff`, `local_quasiSober_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
