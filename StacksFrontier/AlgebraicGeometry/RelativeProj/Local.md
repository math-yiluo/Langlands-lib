# Local structure morphisms for relative Proj

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A graded ring homomorphism induces a ring map `zeroHom` on degree-zero parts. The map of projective spectra on its domain of definition commutes with the structure maps to the spectra of those parts (`mapHom_toSpecZero`). This follows first on standard affine charts by compatibility of the degree-zero maps with homogeneous localization. If the domain is the whole Proj, the induced morphism `mapHomOfTop` makes the full square of scheme morphisms commute (`mapHomOfTop_toSpecZero`).

For a graded algebra on the affine site of a scheme, `toOpen` gives the map from a Proj chart `projOver U` to its affine base open U via the degree-zero structure map, and `toBase` composes with the open inclusion. `transition` is defined for a restriction with full domain; it is compatible with both structure maps (`transition_toBase`, and the commuting square `transition_toOpen` over U ⊆ V). Over the identity inclusion the transition is the identity (`transition_id`). Principal-open restrictions give such transitions (`resMap`). The module docstring also lists a local description of a transition on a standard open; that lemma is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.8.5 | `mapHom_toSpecZero` | Case A' = S'_0 |
| EGA | II 3.1.1 | `projOver` | partial |
| EGA | II 3.1.1 | `resMap` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 29 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProj.GradedAlgebra.ι_transition`, `Stacks.AlgebraicGeometry.RelativeProj.zeroHom_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
