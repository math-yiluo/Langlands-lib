# Flasque sheaves of modules are acyclic for sections

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.FlasqueModulesAreAcyclic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X, with X, the rings and the modules in one universe. `rightAcyclic_evaluation_of_isFlasque` proves that a sheaf of R-modules F whose underlying sheaf of abelian groups is flasque is right acyclic, in the sense of `stacksRightAcyclic`, for the sections functor Γ(U, −) = `SheafOfModules.evaluation R (op U)` on any open U: the unit of the right derived functor of Γ(U, −) on K⁺ is an isomorphism at F placed in degree 0. The derived categories and the right derived functor are typeclass hypotheses; U = ⊤ gives global sections.

The proof applies the criterion `Functor.le_rightAcyclic` to the class of flasque sheaves. Every sheaf embeds into an injective sheaf, which is flasque by `InjectiveRestriction.injective_restriction_surjective`. In a short exact sequence with flasque first two terms the third term is flasque and the sections over U stay short exact.

The instance `evaluation_additive` records that evaluation on an open is additive.

The result is Tag 09SY, a special case of SGA 4 V 4.6.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09SY](https://stacks.math.columbia.edu/tag/09SY) | `rightAcyclic_evaluation_of_isFlasque` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 4.6 | `rightAcyclic_evaluation_of_isFlasque` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/FlasqueModulesAreAcyclic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
