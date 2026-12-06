# Zero-dimensional fibres and finite type of finite pushforwards

Module `StacksFrontier.AlgebraicGeometry.TopDegreeFiniteType.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ Y` locally of finite type, `locallyQuasiFinite_of_forall_topologicalKrullDim_fiber_le_zero` gives local quasi-finiteness if each scheme-theoretic fibre has topological Krull dimension at most zero. Each fibre is locally Noetherian by local finite type over its residue field, and the dimension bound makes it locally Artinian, hence discrete. If `f` is proper, `isFinite_of_isProper_of_forall_topologicalKrullDim_fiber_le_zero` upgrades this to finiteness by Zariski's main theorem (Tag 02OH), in Mathlib's form `IsFinite.of_isProper_of_locallyQuasiFinite`.

For a quasi-coherent module `F`, `isFiniteType_of_forall_moduleFinite_sections` proves finite type if its sections over every affine open form a finite module over the functions on that open. On those opens, `F` is associated with the corresponding finite module. If `f` is finite and `F` on `X` is quasi-coherent of finite type, `isFiniteType_pushforward_of_isFinite` applies the criterion to the ordinary pushforward, using finiteness of its sections on each affine of `Y`. There is no Noetherianity hypothesis on `Y`. The conclusion is finite type, not coherence or a statement about higher direct images: the module docstring also announces the finite-type conclusion of Tag 0EX4 for higher direct images, which is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.4.5 | `isFinite_of_isProper_of_forall_topologicalKrullDim_fiber_le_zero` | special case |
| EGA | IV 18.12.4 | `isFinite_of_isProper_of_forall_topologicalKrullDim_fiber_le_zero` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeFiniteType/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeFiniteType.rightDerived_pushforward_isFiniteType_of_isProper_of_fiber_dimension_le_zero`, `Stacks.AlgebraicGeometry.TopDegreeFiniteType.rightDerived_pushforward_isFiniteType_of_isProper_of_forall_moduleFinite_sections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
