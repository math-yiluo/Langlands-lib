# Local trivializations of twists on absolute Proj

Module `StacksFrontier.AlgebraicGeometry.TwistMapsInvertible.Absolute`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_mem_restrict_isoUnit_twistingSheaf`: for a graded ring `𝒜`, integers n and c with nd = c, and a point x of the ratio locus W_d of `Proj 𝒜`, there is an open neighbourhood V of x on which the restriction of 𝒪(c) is isomorphic to the unit. The neighbourhood is a standard open D₊(pq) with p, q homogeneous and deg p = deg q + d, on which (p/q)ⁿ trivializes the twist; the trivialization is built on the slice site and moved to the open subscheme.

`exists_mem_restrict_isoUnit_twistingSheaf_of_adjoin`: if `𝒜 1` generates over `𝒜 0`, the degree-one ratio locus is all of `Proj 𝒜`, so every twist 𝒪(n), n any integer, is trivial near every point. `isInvertibleModule_twistingSheaf_of_adjoin` then applies the local triviality criterion for invertibility: every 𝒪(n) is invertible in the library's `Stacks.Ample.IsInvertibleModule` sense (Tag 01MW at d = 1, on all of Proj).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.6.1 | `isInvertibleModule_twistingSheaf_of_adjoin` | more general |
| EGA | II 3.2.5 | `isInvertibleModule_twistingSheaf_of_adjoin` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistMapsInvertible/Absolute.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
