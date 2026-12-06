# Geometrically connected fibres of the Stein factor

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X → S` with the canonical map `𝒪_S ⟶ f_*𝒪_X` (`f.c`) an isomorphism and a nonempty fibre at s, `eq_zero_or_one_of_isIdempotentElem_of_extendsOverNeighbourhood` shows that a fibre idempotent extending over a neighbourhood is trivial. The extended section comes from the base; the compatibility of the fibre square on sections identifies its restriction with a scalar from `κ(s)`. With these same hypotheses and proper f, `connectedSpace_fiber_of_extendsOverNeighbourhood` uses extension of all fibre idempotents to deduce connectedness. For proper surjective f with `f.c` an isomorphism, `geometricallyConnected_fiberToSpecResidueField_of_etaleNeighborhood` obtains geometric connectedness of the fibre at s when extension of idempotents holds on the fibre of every étale neighbourhood of (S, s); flat base change carries the isomorphism `f.c` to those neighbourhoods.

For a proper morphism, `geometricallyConnected_toNormalization_of_isProper` proves that the first morphism of the Stein factorization has geometrically connected fibres without an extra extension hypothesis. Properness of this first factor persists over the étale neighbourhoods, so the proper idempotent-extension theorem supplies the input to `geometricallyConnected_toNormalization_of_etaleNeighborhood`.

The module docstring also announces results on fibres with Γ(X_s, 𝒪_{X_s}) = κ(s), on the case of a flat `Spec κ(s) ⟶ S`, and a form of the Stein-factor statement conditional on extension over the points of the base itself; apart from `flat_fromSpecResidueField_of_isIso_residue` (flatness of `Spec κ(x) ⟶ X` when `X.residue x` is an isomorphism), they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03H2](https://stacks.math.columbia.edu/tag/03H2) | `geometricallyConnected_toNormalization_of_isProper` | clause (1), the geometric connectedness conjunct: the first factor of the Stein factorization of a proper morphism has geometrically connected fibres, over an arbitrary base. The properness conjunct of the same clause is isProper_toNormalization |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.3.4 | `geometricallyConnected_toNormalization_of_isProper` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/ConnectedFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 13 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.geometricallyConnected_fiberToSpecResidueField_of_extendsOverNeighbourhood`, `Stacks.AlgebraicGeometry.geometricallyConnected_fiberToSpecResidueField_of_flat`, `Stacks.AlgebraicGeometry.geometricallyConnected_fiberToSpecResidueField_of_isIso_appTop`, `Stacks.AlgebraicGeometry.geometricallyConnected_fiberToSpecResidueField_of_isIso_residue`, `Stacks.AlgebraicGeometry.isIso_appTop_fiberToSpecResidueField_of_extendsOverNeighbourhood`, `Stacks.AlgebraicGeometry.isIso_c_fiberToSpecResidueField_of_flat`, `Stacks.SteinFactorization.connectedSpace_fiber_toNormalization_of_extendsOverNeighbourhood`, `Stacks.SteinFactorization.geometricallyConnected_fiberToSpecResidueField_toNormalization_of_flat`, `Stacks.SteinFactorization.geometricallyConnected_fiberToSpecResidueField_toNormalization_of_isIso_residue`, `Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_extendsOverNeighbourhood`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
