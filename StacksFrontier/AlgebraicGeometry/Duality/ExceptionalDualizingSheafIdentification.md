# The normalized dualizing sheaf of the exceptional curve

Module `StacksFrontier.AlgebraicGeometry.Duality.ExceptionalDualizingSheafIdentification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the blowup situation of [Tag 0B4W](https://stacks.math.columbia.edu/tag/0B4W), let `X` be the blowup of `Spec A` at the maximal ideal, `E` the exceptional curve over the residue field, and `ω_X` normalized relative to a dualizing module for `A`. The theorem `AlgebraicGeometry.BlowUpDualizing.nonempty_exceptionalDualizingModule_iso_dualizingSheafOverField` gives an isomorphism (stated with `Nonempty`) between `exceptionalDualizingModule`, the first cohomology sheaf of exact-support derived Hom for the exceptional immersion applied to `ω_X` in degree zero at `HasDerivedCategory.standard`, and the dualizing sheaf `Stacks.Duality.dualizingSheafOverField g` of `E` over the residue field. The proof propagates the normalization along `g ≫ j = i ≫ f` at the locally small models (local instances of the file), compares the right adjoint for the exceptional immersion with derived sheaf Hom (Tag 0A9X), and crosses models with `Stacks.Duality.AnyModel.derivedSheafHomExactSupportModelIso` for exact-support derived Hom and `StacksDraft.DerivedModel.modelSingleFunctorIso` for placement in degree zero, the latter built from `StacksDraft.DerivedModel.modelCompQhIso`.

Combining this identification with the Cartier adjunction formula and the normal sheaf `𝒪_E(−1)` gives `ω_E ≅ ω_X|_E ⊗ 𝒪_E(−1)` (`AlgebraicGeometry.BlowUpDualizing.nonempty_dualizingSheafOverField_iso_curveTwist`). The inverse twist gives `ω_X|_E ≅ ω_E ⊗ 𝒪_E(1)` (`AlgebraicGeometry.BlowUpDualizing.nonempty_pullback_iso_dualizingSheafOverField_twist`). These are the sheaf isomorphisms of clause (1), not assertions of clauses (2) or (3).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B64](https://stacks.math.columbia.edu/tag/0B64) | `nonempty_dualizingSheafOverField_iso_curveTwist` | clause (1) in Situation 0B4W: for omega_A a dualizing module for A and omega_X the dualizing module of the blowup X of Spec(A) in the maximal ideal, normalized relative to omega_A as in Remark 0B4R (DualizingNormalization: omega_X dualizing with f^!(omega_A) = omega_X in degree zero), omega_E = omega_X\|_E tensor O_E(-1), omega_E the dualizing sheaf dualizingSheafOverField g of the exceptional curve E as a proper curve over kappa. The source's route, Lemmas 0AA4 and 0A9X, is followed: the adjunction formula and the normal sheaf O_E(-1) give H^1(a(omega_X)) = omega_X\|_E tensor O_E(-1), and the propagation of the normalization along g ; j = i ; f identifies H^1(a(omega_X)) with dualizingSheafOverField g. The non-regularity of A is not used and not assumed (a generalization). Nothing is carried |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ExceptionalDualizingSheafIdentification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
