# Higher direct images after a closed immersion

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersionRelativeLeray.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion i : Z → X and a morphism of schemes f : X → S, `rightDerivedPushforwardCompIso` gives a natural isomorphism of Rⁿ(f∘i)_* with Rⁿf_*∘i_* for every n ≥ 0. By `isFlasque_toSheaf_modulePushforward`, the direct image of an injective module along any morphism of ringed spaces is flasque as a sheaf of abelian groups; hence, by `rightAcyclic_pushforward_pushforward_obj_of_injective`, it is acyclic for a further direct image, for arbitrary i and f. Together with exactness of i_* for a closed immersion, this collapses the derived functor of the composite.

`rightDerivedPushforwardObjIso` evaluates the comparison at a module G. `isCoherent_rightDerived_pushforward_iff` and `forall_isCoherent_rightDerived_pushforward_iff` transport coherence in one degree or in every degree across this isomorphism. They do not assert that the higher direct images are coherent without further assumptions; the module docstring also lists a result giving such coherence from vanishing, which is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.2.4 | `rightAcyclic_pushforward_pushforward_obj_of_injective` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersionRelativeLeray/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ClosedImmersionRelativeLeray.forall_isCoherent_rightDerived_pushforward_pushforward`, `Stacks.AlgebraicGeometry.ClosedImmersionRelativeLeray.isZero_rightDerived_pushforward_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
