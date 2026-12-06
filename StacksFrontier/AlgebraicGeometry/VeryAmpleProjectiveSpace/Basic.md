# Relative very ampleness from a projective-space immersion

Module `StacksFrontier.AlgebraicGeometry.VeryAmpleProjectiveSpace.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over an affine base `S`, an immersion into `ℙⁿ_S` makes the pulled-back hyperplane sheaf very ample, in the sense of `Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple` (Stacks, Tags 01VT and 01VM).

- `nonempty_pullback_inv_twistOne_iso`: for affine `S`, the hyperplane sheaf `𝒪(1)` of `ℙⁿ_S` is isomorphic to the pullback, along the inverse of the isomorphism `𝐏(𝒪_S^{n+1}) ≅ ℙⁿ_S` (Stacks, Tag 01OE), of the degree-one twist of the projective bundle of the free module `𝒪_S^{n+1}`. It is `Stacks.SymGraded.hasFreeBundleTwistOne` pulled back along that inverse.
- `isRelativelyVeryAmple_of_immersion`: let `S` be affine, `f : X ⟶ S`, `L` an invertible `𝒪_X`-module and `j : X ⟶ ℙⁿ_S` an immersion whose composite with the projection to `S` is `f`, with `L ≅ j^* 𝒪(1)`. Then `L` is very ample relative to `f`. The witness is the free module `𝒪_S^{n+1}` with the immersion `j` followed by the inverse of the Tag 01OE isomorphism; the twist is carried across by the previous lemma.
- `isRelativelyVeryAmple_of_immersion_over`: the same for `g : S' ⟶ S` with `S'` affine (`S` arbitrary), `f : X ⟶ S'` and an immersion `j : X ⟶ ℙⁿ_S` lying over `f ≫ g`, with `L ≅ j^* 𝒪(1)`; then `L` is very ample relative to `f`. The proof lifts `j` to `j' : X ⟶ ℙⁿ_{S'}` with structure map `f` and the same projection to the integral model; `j'` followed by `ℙⁿ_{S'} ⟶ ℙⁿ_S` is `j`, so `j'` is an immersion, and the twists agree because both are the integral `𝒪(1)` pulled back along the common projection.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.4.10 | `isRelativelyVeryAmple_of_immersion_over` | (v) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VeryAmpleProjectiveSpace/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
