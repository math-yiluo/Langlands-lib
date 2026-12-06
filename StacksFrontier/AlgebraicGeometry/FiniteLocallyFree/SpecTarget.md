# Finite locally free morphisms to an affine scheme

Module `StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.SpecTarget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file treats the library's predicate `IsFiniteLocallyFree` for a morphism `f : X ⟶ Spec R`.

- `sheafOfModules_isFiniteLocallyFree_iff_module`: for `f` affine, the direct image `f_* 𝒪_X` is a finite locally free sheaf of modules if and only if `Γ(X, ⊤)` is a finite locally free `R`-module, for the algebra structure given by `f`.
- `isFiniteLocallyFree_iff_of_specTarget`: `f` is finite locally free if and only if it is finite, flat and locally of finite presentation.

The first result uses that `f_* 𝒪_X` is quasi-coherent, hence the sheaf associated with its global sections, and the comparison between finite local freeness of that sheaf and of the module. The second then follows from `Module.isFiniteLocallyFree_iff` (finite locally free equals flat and finitely presented), Mathlib's descriptions of finite, flat and finitely presented morphisms of affine schemes by their ring maps, and the fact that a finite algebra is finitely presented as an algebra exactly when it is as a module.

The ring map used throughout is the global-section map precomposed with `(Scheme.ΓSpecIso R).inv`.

Reference: Tag 02KB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/SpecTarget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
