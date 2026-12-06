# Module pullback and pushforward for site-presented ringed topoi

Module `StacksFrontier.CategoryTheory.Sites.Modules.RingedToposHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`RingedToposSiteHom X Y`, for `X : RingedTopos.{v, u, w}` and `Y : RingedTopos.{v', u', w}` sharing the section universe `w`, consists of a continuous functor `u : Y.C ⥤ X.C` in the opposite direction and a map of sheaves of commutative rings `fSharp : O_Y ⟶ u_* O_X`. Continuity alone does not make it a morphism of topoi. `fSharpPresheaf` and `fSharpRing` read `fSharp` on presheaves of rings and on sheaves of rings, forgetting commutativity.

`pushforwardTopos` is Mathlib's `SheafOfModules.pushforward` along `fSharpRing` (restriction of scalars of the direct image), additive by `pushforwardTopos_additive`. For sites small in `w` (`RingedTopos.{w, w, w}`), with weak sheafification and `WEqualsLocallyBijective` for abelian groups on `X`, `pullbackTopos` is Mathlib's `SheafOfModules.pullback`, `pullbackPushforwardAdjunctionTopos` shows it is left adjoint to `pushforwardTopos`, and `pullbackTopos_additive` follows. `presheafPushforward_isRightAdjoint` gives the left adjoint of the presheaf pushforward, from existence of the presheaf pullback of every module presheaf.

The module docstring and the note of the tag 03D6 also mention composition, the underlying morphism of topoi and the identification of the pullback with the sheafification of `O_X ⊗_{f⁻¹ O_Y} f⁻¹ G`; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03D6](https://stacks.math.columbia.edu/tag/03D6) | `pushforwardTopos` | part (1): pushforward of sheaves of modules along a morphism of ringed topoi, presented by a morphism of the underlying sites |
| [03D6](https://stacks.math.columbia.edu/tag/03D6) | `pullbackTopos` | part (2): pullback of sheaves of modules along a morphism of ringed topoi, presented by a morphism of the underlying sites, both of which are small in the universe of the sections of the structure sheaves; characterised as the left adjoint of the pushforward and identified with the sheafification of `O_X ⊗_{f⁻¹ O_Y} f⁻¹ G` in `pullbackToposIso` |
| [03D7](https://stacks.math.columbia.edu/tag/03D7) | `pullbackPushforwardAdjunctionTopos` | ringed topoi, with the geometric morphism presented by a continuous functor between the underlying sites and the two structure sheaves sharing the universe of their sections |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 Vbis 1.3.6 | `pushforwardTopos` | special case |
| EGA | 0 4.3.1 | `pullbackTopos` | Ψ* functor |
| SGA | 4 IV 13.2.2 | `pullbackTopos` | commutative O, sites |
| SGA | 4 IV 13.4 | `pullbackPushforwardAdjunctionTopos` | (a) 13.4.1 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/RingedToposHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 14 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedToposSiteHom.comp`, `AlgebraicGeometry.RingedToposSiteHom.instIsLeftAdjointSheafOfModulesCRingSheafOPullbackTopos`, `AlgebraicGeometry.RingedToposSiteHom.pullbackToposIso`, `AlgebraicGeometry.RingedToposSiteHom.toToposHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
