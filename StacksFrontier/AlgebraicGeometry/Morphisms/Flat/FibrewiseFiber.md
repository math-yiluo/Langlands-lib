# The fibrewise criterion for relative flatness at a point

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseFiber`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ Y`, `g : Y ⟶ S` and a point `s` of `S`, `fiberHom f g s : (f ≫ g).fiber s ⟶ g.fiber s` is the induced map of fibres `X_s ⟶ Y_s`; it commutes with the fibre inclusions and with the maps to `Spec κ(s)` (`fiberHom_fiberι`, `fiberHom_fiberToSpecResidueField`), and `isPullback_fiberHom` shows that `X_s` is the base change of `f` to `Y_s`. For an `𝒪_X`-module `F`, a point `x` and `s = g (f x)`, `IsFlatOverBaseAndFiberAt f g F x` means that `F` is flat over `S` at `x` and its pullback to `X_s` is flat over `Y_s` at `(f ≫ g).asFiber x`; `IsFlatOverIntermediateAt f g F x` means that `g` is flat at `f x` and `F` is flat over `Y` at `x`. `stalkModule` is the module structure of a stalk of `F` over the local ring.

`isFlatOverBaseAndFiberAt_iff` proves these conditions equivalent when `f ≫ g` is locally of finite presentation, `g` is locally of finite type, `F` is of finite presentation (`F.IsFinitePresentation`) and the stalk `F_x` is nonzero. The fibre stalk comparisons identify the module and ring on the fibre with quotients by the maximal ideal of the base stalk. The finitely presented local fibrewise criterion then gives flatness of `Y` over `S` at `f x` and of `F` over `Y` at `x`; the reverse direction also uses transitivity and preservation on the fibre. The nonzero stalk hypothesis belongs to the equivalence and is needed to deduce flatness of the intermediate morphism. The Noetherian form of the criterion (Tag 039B) that the module docstring announces is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [039C](https://stacks.math.columbia.edu/tag/039C) | `isFlatOverBaseAndFiberAt_iff` | fibrewise criterion |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.3.10 | `isFlatOverBaseAndFiberAt_iff` | 2°) a) ⇔ b) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Flat/FibrewiseFiber.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 21 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Flatness.isFlatOverBaseAndFiberAt_iff_of_isLocallyNoetherian`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
