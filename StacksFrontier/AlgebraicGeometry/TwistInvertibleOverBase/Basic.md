# The hyperplane sheaf over an arbitrary base

Module `StacksFrontier.AlgebraicGeometry.TwistInvertibleOverBase.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The hyperplane sheaf 𝒪(1) on relative projective space ℙⁿ_S over any scheme S is invertible, for every n.

- `isInvertible_twistingSheafAtUniverse`: 𝒪(1) on the integral model `projectiveSpaceAtUniverse n` is invertible in the sense of `Stacks.SheafOfModules.IsInvertible`; the polynomial ring is generated in degree one over its degree-zero part, so every twist on its Proj is invertible. The instance `isInvertibleModule_twistingSheafAtUniverse` restates this in the sense of `Stacks.Ample.IsInvertibleModule`.
- `isInvertibleModule_projectiveSpaceTwistingSheaf` (an instance): `projectiveSpaceTwistingSheaf n S` is invertible, since it is defined as the pullback of the integral 𝒪(1) along ℙⁿ_S ⟶ ℙⁿ_ℤ and invertibility is stable under pullback (Tag 0B8L).
- `isInvertibleModule_pullback_projectiveSpaceTwistingSheaf` (an instance): i^*𝒪(1) is invertible for every i : X ⟶ ℙⁿ_S.

The module docstring also announces that an epimorphism between an invertible M and i^*𝒪(1) gives an isomorphism; that result is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.6.1 | `isInvertible_twistingSheafAtUniverse` | special case |
| EGA | II 3.2.5 | `isInvertible_twistingSheafAtUniverse` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistInvertibleOverBase/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.TwistInvertibleOverBase.nonempty_iso_of_epi_pullback_twistingSheaf`, `Stacks.TwistInvertibleOverBase.nonempty_iso_of_epi_to_pullback_twistingSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
