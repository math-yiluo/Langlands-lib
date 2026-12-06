# Étale neighbourhoods of a point of a scheme

Module `StacksFrontier.AlgebraicGeometry.Flatness.EtaleNeighborhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a point `s` of a scheme `S`, the file defines étale neighbourhoods of `(S, s)` and elementary neighbourhoods, those inducing a trivial extension of residue fields.

## Definitions

- `EtaleNeighborhood S s` (Tag 02LE, part (1)): a scheme `U` with an étale morphism `toBase : U ⟶ S` and a point of `U` mapping to `s`.
- `residueFieldMap`: the map `κ(s) ⟶ κ(u)` at the distinguished point `u`, the residue-field map of `toBase` transported along the equality of points.
- `IsElementary` (part (3)): this map is an isomorphism.
- `self S s` (the identity of `S`), `ofEtale f x` (an étale `f` and a point `x` of its source, as a neighbourhood of `f x`), and `comp U V` (a neighbourhood `V` of the distinguished point of `U`, viewed as a neighbourhood of `(S, s)`).

## Results

- `isElementary_iff`: elementary exactly when the residue-field map of `toBase` at the distinguished point is an isomorphism.
- `isElementary_self` and `isElementary_ofEtale_of_isOpenImmersion`: the identity, and an open immersion with any point of its source, are elementary.
- `IsElementary.comp`: a composite of elementary neighbourhoods is elementary.

## To watch for

The scheme of a neighbourhood lies in the same universe as `S`. The morphisms of étale neighbourhoods and the category they form, which the module docstring announces, are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02LE](https://stacks.math.columbia.edu/tag/02LE) | `EtaleNeighborhood` | part (1) |
| [02LE](https://stacks.math.columbia.edu/tag/02LE) | `IsElementary` | part (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/EtaleNeighborhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 25 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.EtaleNeighborhood.Hom`, `AlgebraicGeometry.EtaleNeighborhood.Hom.ctorIdx`, `AlgebraicGeometry.EtaleNeighborhood.Hom.ext`, `AlgebraicGeometry.EtaleNeighborhood.Hom.hom`, `AlgebraicGeometry.EtaleNeighborhood.Hom.map_point`, `AlgebraicGeometry.EtaleNeighborhood.Hom.mk`, `AlgebraicGeometry.EtaleNeighborhood.Hom.over`, `AlgebraicGeometry.EtaleNeighborhood.comp_hom`, `AlgebraicGeometry.EtaleNeighborhood.id_hom`, `AlgebraicGeometry.EtaleNeighborhood.instCategory`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
