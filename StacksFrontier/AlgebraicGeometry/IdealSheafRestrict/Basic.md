# Finite limits and restriction to an open

Module `StacksFrontier.AlgebraicGeometry.IdealSheafRestrict.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion j : U ⟶ V of schemes, the instance `preservesFiniteLimits_restrictFunctor` shows that restriction of modules along j, `Scheme.Modules.restrictFunctor j`, preserves finite limits, in particular kernels. It is the left exactness of the pushforward presentation of this restriction functor.

The isomorphism between the restriction of the ideal sheaf of k ≫ j and the ideal sheaf of k, and the structure-sheaf maps that the module docstring announces, are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 11.2.2 | `preservesFiniteLimits_restrictFunctor` | special case |
| SGA | 4 IV 13.7 | `preservesFiniteLimits_restrictFunctor` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IdealSheafRestrict/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 1 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
