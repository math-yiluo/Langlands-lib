# Base change of the zero scheme of a section

Module `StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on a scheme X, a global section s and an arbitrary morphism `f : X′ ⟶ X`, the instance `pullback_isInvertible` (Stacks 0B8L) makes f^*L invertible, and `zeroScheme_pullback` (Stacks 0B6Y) states that the zero scheme of f^*s is the scheme-theoretic inverse image of the zero scheme of s: `Z(f^* s) = f⁻¹(Z(s))` as quasi-coherent ideal sheaves on X′.

The proof applies the universal property of the zero scheme (Stacks 02OR) twice. Two private lemmas say that s pulls back to zero on its own zero scheme, and that s pulls back to zero along a composite exactly when it does so in two steps; the latter uses that the comparison of iterated pullbacks is injective on global sections (`pullbackGlobalSections_injective_pullbackComp`). Since f^*s vanishes on Z(f^*s), the closed immersion of Z(f^*s) followed by f factors through Z(s); every cone over f and the inclusion of Z(s) kills f^*s, so it factors through Z(f^*s), and the square is cartesian. Taking kernels, Z(f^*s) is the kernel of its closed immersion, which the square identifies with the first projection of the fibre product up to an isomorphism, and kernels do not change under precomposition with an isomorphism. Neither flatness of f nor regularity of s is assumed.

With Mathlib's `AlgebraicGeometry.Scheme.IdealSheafData.comapIso`, which identifies the inverse-image closed subscheme with the fibre product X′ ×_X Z(s), and `comapIso_hom_fst`, `comapIso_hom_snd`, which identify its two projections, this gives the cartesian square of Stacks 0B6Y.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B6Y](https://stacks.math.columbia.edu/tag/0B6Y) | `zeroScheme_pullback` | the pulled-back zero scheme |
| [0B6Y](https://stacks.math.columbia.edu/tag/0B6Y) | `AlgebraicGeometry.Scheme.IdealSheafData.comapIso` | the cartesian square |
| [0B6Y](https://stacks.math.columbia.edu/tag/0B6Y) | `AlgebraicGeometry.Scheme.IdealSheafData.comapIso_hom_fst` | the pulled-back inclusion |
| [0B6Y](https://stacks.math.columbia.edu/tag/0B6Y) | `AlgebraicGeometry.Scheme.IdealSheafData.comapIso_hom_snd` | the map to the original zero scheme |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 19.4.1 | `AlgebraicGeometry.Scheme.IdealSheafData.comapIso` | more general |
| EGA | I 4.4.1 | `AlgebraicGeometry.Scheme.IdealSheafData.comapIso_hom_fst` | closed case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ZeroSchemePullback/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
