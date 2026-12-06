# Injective abelian sheaves are flasque

Module `StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.FlasqueSoft`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space in `TopCat.{u}` and F a sheaf of abelian groups on X with values in `AddCommGrpCat.{v}`; the coefficient universe v is independent of u.

## Main result

- `isFlasque_of_injective`: if F is an injective object of the category of abelian sheaves, then F is flasque: for opens V ⊆ U, the restriction F(U) → F(V) is an epimorphism of abelian groups, that is, surjective.

The proof is Tag 01EA as recorded in `injective_abelian_restriction_surjective`, combined with the fact that epimorphisms of abelian groups are the surjections.

## Watch for

The module docstring announces that the restriction of a flasque sheaf to a quasi-compact subset with separated points is soft and acyclic for global sections; the file proves neither.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 4.6 | `isFlasque_of_injective` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/FlasqueSoft.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Topology.isSoft_pullback_of_isFlasque`, `Stacks.Topology.rightAcyclic_sections_pullback_of_isFlasque`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
