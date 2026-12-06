# Finite local freeness is Zariski local on the base

Module `StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.LocalAtTarget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file shows that the library's predicate `IsFiniteLocallyFree` for morphisms of schemes is invariant under isomorphisms and can be checked on an open cover of the target. By `isFiniteLocallyFree_iff_pointwise` (from another file), `f : X ⟶ S` is finite locally free when it is affine and the direct image `f_* 𝒪_X` is a finite locally free `𝒪_S`-module; everything is reduced to that direct image.

- `restrictPushforwardStructureSheafIso f V`: the restriction of `f_* 𝒪_X` to an open `V ⊆ S` is isomorphic to the direct image of the structure sheaf along `f ∣_ V`.
- `isFiniteLocallyFree_respectsIso` (instance): finite local freeness is stable under composing with isomorphisms of the source and of the target.
- `isFiniteLocallyFree_isZariskiLocalAtTarget` (instance): finite local freeness is Zariski local on the base.

The private helpers handle restriction to an open and gluing from an open cover indexed by a type in the universe of the schemes, using the Zariski locality of affineness and the corresponding statements for sheaves of modules.

Reference: Tag 02KA.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/LocalAtTarget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
