# Cofiltered limits of schemes with affine transition maps

Module `StacksFrontier.AlgebraicGeometry.CofilteredLimits.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A cofiltered diagram of schemes whose transition morphisms are affine has a limit in the category of schemes. The limit is built locally over a base: over each affine open `U` of `S`, the schemes `F k ×_S U` are affine and have a limit (the spectrum of a colimit of rings), and these local limits glue along the cover of `S` by all its affine opens.

## Main results

- `hasLimit_of_isCofiltered_of_isAffineHom` (an instance): for `I` cofiltered and `D : I ⥤ Scheme` with every `D.map f` affine, `HasLimit D`.
- `CofilteredLimit.hasLimit_of_isAffineHom_of_isCofiltered`: the relative form. For `K` cofiltered, `F : K ⥤ Scheme`, and affine morphisms `p k : F k ⟶ S` compatible with the transition maps, `F` has a limit.
- `CofilteredLimit.hasLimit_of_isAffine`: any diagram of affine schemes has a limit.

## Construction

- `pbDiagram p hp U`: the diagram `k ↦ F k ×_S U`, affine for `U` an affine open; `pbLimitFunctor` sends `U` to its limit, with structure map `pbLimitHom U` to `U` (independent of the index because `K` is cofiltered).
- `isPullback_pbResLimit`: for affine opens `U ≤ V`, the limit over `U` is the pullback of the limit over `V` along `U ⟶ V`. This makes `gluingData` a relative gluing datum over `S.directedAffineCover`, the cover of `S` by all its affine opens.
- `gluedCone`: the glued scheme with projections `gluedπ k`; `isLimitGluedCone` shows it is a limit. A cone is restricted to the preimages of the affine opens of `S` (`coneCover`), mapped into the local limits (`coneLocal`), and the local maps are glued (`coneDesc`); uniqueness uses that each local limit is the pullback of `U ⊆ S` along the glued scheme's map to `S`.

The absolute statement applies the relative one to the diagram over `I/i₀` for a fixed object `i₀`, with `S = D i₀`, and uses that the forgetful functor from `I/i₀` is initial.

## Watch for

- The index category and the schemes live in the same universe `u` (`Category.{u} I` with `I : Type u`).
- Only existence is proved here. The other two parts of the Stacks lemma (affine projections; inverse image of an open as a limit) are attributed in the table of tags below to Mathlib declarations, which the file's comment says hold for any limiting cone.

## References

Tag 01YX (existence) on `hasLimit_of_isCofiltered_of_isAffineHom`; the file also names section 01YV, which announces this construction. The table of tags below assigns parts (1) and (2) of Tag 01YX to Mathlib's `isAffineHom_π_app` and `isLimitOpensCone`; the table of references below gives places in SGA and EGA.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01YX](https://stacks.math.columbia.edu/tag/01YX) | `hasLimit_of_isCofiltered_of_isAffineHom` | existence |
| [01YX](https://stacks.math.columbia.edu/tag/01YX) | `AlgebraicGeometry.isAffineHom_π_app` | part (1) |
| [01YX](https://stacks.math.columbia.edu/tag/01YX) | `AlgebraicGeometry.isLimitOpensCone` | part (2) |
| [01YV](https://stacks.math.columbia.edu/tag/01YV) | `AlgebraicGeometry.hasLimit_of_isCofiltered_of_isAffineHom` | the construction of the limit of an inverse system of schemes whose transition morphisms are affine (Lemma 01YX) |
| [01YV](https://stacks.math.columbia.edu/tag/01YV) | `AlgebraicGeometry.isAffineHom_π_app` | the projections of the limit are affine (Lemma 01YX (1)) |
| [01YV](https://stacks.math.columbia.edu/tag/01YV) | `AlgebraicGeometry.isLimitOpensCone` | the inverse image of an open subscheme under a projection is the limit of its inverse images (Lemma 01YX (2)) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 VII 5.1 | `hasLimit_of_isCofiltered_of_isAffineHom` | existence of lim |
| EGA | IV 8.13.4 | `AlgebraicGeometry.isAffineHom_π_app` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CofilteredLimits/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 104 declarations of the source file 101 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CofilteredLimit.coneCover_f_eq`, `AlgebraicGeometry.CofilteredLimit.coneCover_trans_eq`, `AlgebraicGeometry.CofilteredLimit.isThin_affineOpens`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
