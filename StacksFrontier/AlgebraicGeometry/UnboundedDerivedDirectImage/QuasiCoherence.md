# Unbounded derived direct image on scheme modules

Module `StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact quasi-separated morphism f : X ⟶ S, `derivedPushforwardModules` is the ringed-space derived direct image read as D(𝒪_X) ⥤ D(𝒪_S), and `derivedPushforwardModulesUnit` is its comparison from degreewise pushforward on the homotopy category. `derivedPushforwardModules_isRightDerivedFunctor` gives the derived universal property at quasi-isomorphisms. Shift compatibility (`derivedPushforwardModules_commShift`) follows from that property, and `derivedPushforwardModules_isTriangulated` uses the triangulatedness theorem for total right derived functors of this form.

`preservesQuasicoherentOnAffineTarget` proves the proposition `PreservesQuasicoherentOnAffineTarget`: for every quasi-compact quasi-separated f : X ⟶ S with S affine, Rf_* of an object with quasi-coherent cohomology has quasi-coherent cohomology. It specializes the imported result for quasi-compact quasi-separated targets. It is a statement about the unbounded derived functor, not only about individual higher direct images of sheaves.

The module docstring announces Tag 08D5 part (1) for arbitrary targets and the steps of its dévissage; those results are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 6.2.3 | `preservesQuasicoherentOnAffineTarget` | affine target Y |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/UnboundedDerivedDirectImage/QuasiCoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 6 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.derivedCategoryB_of_iso`, `AlgebraicGeometry.isQuasicoherent_derivedPushforward_affineLocal`, `AlgebraicGeometry.isQuasicoherent_homology_derivedPushforward_of_bounded`, `AlgebraicGeometry.isQuasicoherent_homology_derivedPushforward_of_pure`, `AlgebraicGeometry.isQuasicoherent_homology_derivedPushforward_singleFunctor`, `AlgebraicGeometry.isQuasicoherent_homology_derivedPushforward_single_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
