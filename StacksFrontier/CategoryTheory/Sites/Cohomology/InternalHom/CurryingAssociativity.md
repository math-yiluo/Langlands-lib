# Associativity of transposing maps out of tensor complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CurryingAssociativity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`curryHomEquiv_curryHomEquiv_of_reassociate` compares the two ways of turning `g : A ⟶ SheafHom(B, SheafHom(C, D))` into a chain map out of `Tot(Tot(A ⊗_O B) ⊗_O C)`, for complexes of `O`-modules on a ringed site `X = (C, O)` (universes `RingedSite.{u, u, u}`, with sheafification of abelian sheaves satisfying `WEqualsLocallyBijective`, a sheaf tensor product additive in each variable, and all total tensor complexes). One uncurries twice with `curryHomEquiv`; the other composes `g` with `sheafHomTensorCurryIso X B C D`, uncurries to `Tot(A ⊗_O Tot(B ⊗_O C))`, and precomposes with a supplied morphism `e`. The two agree.

The hypothesis on `e` is that it carries each homogeneous local pure tensor `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. Extensionality on the first two factors followed by evaluation on the third reduces both paths to the same triple evaluation. The theorem does not construct the reassociation map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingAssociativity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
