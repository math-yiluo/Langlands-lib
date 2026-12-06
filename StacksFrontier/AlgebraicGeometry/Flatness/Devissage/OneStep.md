# One-step dévissage of a module

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.OneStep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file defines the basic structures of the dévissage of a finite-type quasi-coherent module `F` on `X` relative to a morphism `f : X ⟶ S` locally of finite type. A one-step dévissage presents `F` as the direct image of a module on a closed subscheme `Z` of `X` that is finite over a smooth `S`-scheme `Y`.

## Definitions

- `OneStepDevissage f F s` (Tag 05H4): schemes `Z`, `Y`, a closed immersion `i : Z ⟶ X` of finite presentation, a finite morphism `π : Z ⟶ Y`, a smooth morphism `g : Y ⟶ S` with geometrically irreducible fibres, with `i ≫ f = π ≫ g`; a finite-type quasi-coherent module `G` on `Z` with an isomorphism `F ≅ i_* G`; `X`, `S`, `Z`, `Y` all affine; and, for every point `t` of `S`, the topological Krull dimension of the fibre of `g` over `t` equals that of the support of the pullback of `F` to the fibre of `f` over `s`.
- `OneStepDevissageAt f F x` (Tag 05H5): a one-step dévissage over `f x` such that `x` lies in the support of `F` on its fibre and the local dimension of that support at `x` equals its dimension, together with points `z` of `Z` and `y` of `Y` with `i z = x`, `π z = y`, `g y = f x`, `π⁻¹{y} = {z}`, and residue field of `y` purely transcendental over the residue field of `f x`.
- `OneStepDevissageAt.StandardShrinking` (Tag 05H9): principal opens `S'`, `X'`, `Z'`, `Y'` (given by global sections) containing `f x`, `x`, `z`, `y` and compatible with the maps, together with a one-step dévissage at `x` of the restriction of `F` to `X'`, whose schemes, maps, module and points are identified by heterogeneous equalities with the canonical restrictions.

## To watch for

- These are the library's own structures, with no counterpart in Mathlib. Dimensions are topological Krull dimensions of stalkwise supports on scheme-theoretic fibres.
- The fibre-dimension condition is required at every point of `S`, not only over `s`.
- A standard shrinking is a structure whose fields include the restricted dévissage; the file proves nothing about when one exists.
- The point `x` is represented in its fibre by `f.asFiber x`, and the algebra structure on the residue field of `y` comes from the residue-field map of `g` transported along `g y = f x`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05H4](https://stacks.math.columbia.edu/tag/05H4) | `OneStepDevissage` |  |
| [05H5](https://stacks.math.columbia.edu/tag/05H5) | `OneStepDevissageAt` |  |
| [05H9](https://stacks.math.columbia.edu/tag/05H9) | `StandardShrinking` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/OneStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
