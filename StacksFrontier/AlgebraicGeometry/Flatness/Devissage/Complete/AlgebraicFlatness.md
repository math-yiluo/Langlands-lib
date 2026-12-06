# An affine flatness consequence of pointed dévissage

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.AlgebraicFlatness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Stacks 05I4 over a local base, read on an affine scheme, with the geometric-to-algebraic direction of the dévissage dictionary of Stacks 05I0 taken as a hypothesis.

- `GeometricCompleteDevissageAtGivesAlgebraic` (definition, a proposition): for every finite type ring map `A → B`, finite `B`-module `N` and prime `q` of `B`, a complete dévissage of `Ñ/Spec B/Spec A` at `q` yields an algebraic complete dévissage of `N/B/A` at `q`.
- `isFinitePresentation_isFlatOver_of_completeDevissageAt`: assume that proposition. Let `A` be a local ring, `X` an affine scheme, `g : X ⟶ Spec A` locally of finite presentation, and `F` a quasi-coherent `𝒪_X`-module of finite type. If `F` has a complete dévissage at a point `z` over the closed point and is flat over `Spec A` at `z`, then `F` is of finite presentation and flat over `Spec A` at every point. The versions `isFinitePresentation_isFlatOver_spec_of_completeDevissageAt` (source `Spec R`) and `isFinitePresentation_isFlatOver_spec_tilde_of_completeDevissageAt` (the module `Ñ`) come first.

The proof for `Ñ` applies the hypothesis to get an algebraic dévissage, from which `N` is finitely presented over `B` and free over `A` (Stacks 05I4); `isFlatOver_spec_tilde_of_flat` turns flatness of `N` over `A` into flatness of `Ñ` at every point. A quasi-coherent module on `Spec R` is written as `Ñ`, and `X` is replaced by `Spec Γ(X, ⊤)`; the conclusions come back to `X` by `isFinitePresentation_isFlatOver_of_surjective_etale_pullback`, which descends finite presentation (fpqc descent along a one-element cover) and flatness over the base along a surjective étale morphism.

The file also proves that a zero module is of finite presentation and flat over any base (`isFinitePresentation_of_isZero`, `isFlatOver_of_isZero`), that a module with trivial stalks is flat (`isFlatOver_of_subsingleton_stalks`), and that the source of a dévissage chain is affine (`isAffine_source_of_devissageChain`).

Every main result takes the proposition as a hypothesis `hdict`; it is proved as `geometricCompleteDevissageAtGivesAlgebraic` in `SpecTranslation`, although the module docstring calls the dictionary unavailable. The equivalence `Module.nonempty_completeDevissageAt_iff` named in the docstring of the definition is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 2.1.2 | `isFlatOver_spec_tilde_of_flat` | Sufficiency |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/AlgebraicFlatness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
