# Stein factorization over a normal integral base

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.NormalBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → S` be proper with X reduced and S normal integral. Assume every generic point of X maps to the generic point `η` of S, and `κ(η) → Γ(X_η, 𝒪)` is an isomorphism. Then `isIso_fromNormalization_of_isNormal` shows that the second factor `f.fromNormalization` of the Stein factorization is an isomorphism. Flat base change at `η` identifies the generic fibre of this factor with `Spec κ(η)` (`isIso_fiberToSpecResidueField_fromNormalization_genericPoint`, which uses `isIso_fromNormalization_of_isIso_appTop`: for a proper morphism to an affine scheme that is an isomorphism on global sections, the second factor is an isomorphism). The generic-point condition rules out extra components, and an integral birational morphism onto a normal integral scheme is an isomorphism.

The theorem `isIso_c_of_isNormal` gives that `f.c : 𝒪_S ⟶ f_*𝒪_X` is an isomorphism, and `geometricallyConnected_of_isNormal` gives geometrically connected fibres using the first factor's geometric connectedness. Both use the generic-fibre condition on functions, not a hypothesis that the generic fibre itself is a single point. The module docstring also lists nonemptiness of the fibres, geometric connectedness of the generic fibre alone, and a variant under a stronger extension hypothesis; these are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AY8](https://stacks.math.columbia.edu/tag/0AY8) | `isIso_c_of_isNormal` | pushforward of the structure sheaf |
| [0AY8](https://stacks.math.columbia.edu/tag/0AY8) | `geometricallyConnected_of_isNormal` | the second conclusion, that f has geometrically connected fibres.  The first conclusion, f_*𝒪_X = 𝒪_S, is isIso_c_of_isNormal |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.3.8 | `geometricallyConnected_of_isNormal` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/NormalBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 12 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SteinFactorization.geometricallyConnected_fiberToSpecResidueField_genericPoint_of_isNormal`, `Stacks.SteinFactorization.geometricallyConnected_of_isNormal_of_extendsOverNeighbourhood`, `Stacks.SteinFactorization.surjective_of_isNormal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
