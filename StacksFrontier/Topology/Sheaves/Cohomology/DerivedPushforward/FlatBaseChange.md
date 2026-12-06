# The base change map for a square of ringed spaces with flat horizontal morphisms

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.FlatBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Consider a commutative square of ringed spaces (`RingedSpace.{u, u}`) with g' : X' ⟶ X, f : X ⟶ S, f' : X' ⟶ S', g : S' ⟶ S and `comm : g' ≫ f = f' ≫ g`. The file constructs the base change map g^* Rf_* ⟶ Rf'_* g'^* of functors on the bounded below derived categories D⁺ of sheaves of modules, when g and g' are flat (`AlgebraicGeometry.IsFlat`). The derived categories are the standard models (a local instance), and the categories of sheaves of modules on X, X' and S are assumed to have enough injectives (`EnoughInjectives` instance arguments).

## Main definitions

- `flatPullback g hg`: the right derived functor on D⁺ of the pullback g^* of sheaves of modules. The flatness hypothesis is not used in its definition.
- `flatPullbackComparison`: for g flat, degreewise pullback followed by localization is isomorphic to localization followed by `flatPullback g hg`; g^* is exact (it preserves finite limits by flatness, Tag 02N4, and finite colimits in general), so the unit of its right derived functor is invertible.
- `squarePushforwardIso`: the isomorphism g'_* ⋙ f_* ≅ f'_* ⋙ g_* given by `comm` and the composition isomorphisms of pushforwards.
- `moduleBaseChange`: the underived base change map f_* ⋙ g^* ⟶ g'^* ⋙ f'_*, the mate of `squarePushforwardIso` under the adjunctions g^* ⊣ g_* and g'^* ⊣ g'_*.
- `baseChangeMap`: the base change map Rf_* ⋙ g^* ⟶ g'^* ⋙ Rf'_* on D⁺ (Tag 02N7), the descent of `moduleBaseChange` to right derived functors (`Stacks.Cohomology.BaseChange.derived`) along `flatPullbackComparison`.

## Watch for

The horizontal functors are the right derived functors of the underived pullbacks on D⁺, which agree with degreewise pullback because g and g' are flat; this is not the base change map for derived pullbacks Lg^* on unbounded derived categories. The module docstring announces the characterization of `baseChangeMap` by its compatibility with the unit of Rf_*, which the file does not contain.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02N7](https://stacks.math.columbia.edu/tag/02N7) | `baseChangeMap` | base-change morphism |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/FlatBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.FlatBaseChange.baseChangeMap_fac`, `Stacks.Cohomology.FlatBaseChange.baseChangeOnHomotopyCategory`, `Stacks.Cohomology.FlatBaseChange.enoughInjectives_ringSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
