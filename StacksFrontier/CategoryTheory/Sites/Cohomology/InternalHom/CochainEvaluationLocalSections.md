# Evaluating internal Hom on local pure tensors

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CochainEvaluationLocalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X : RingedSite.{u, u, u}`, with weak sheafification and `WEqualsLocallyBijective` for abelian groups, additivity of the tensor product of sheaves of modules in each variable, and total complexes of tensor products of complexes; let `A`, `B`, `D` be cochain complexes of `O`-modules. For sections `a` of `A` in degree `t` and `l` of `B` in degree `r` over an object `W`, write `a ⊗ l` for their local pure tensor `tensorComplexSection` in degree `c = t + r`.

- `curryCochainEquiv_v_app_tensorComplexSection`: for a degree-`n` cochain `z : A ⟶ SheafHom(B, D)`, the curried cochain `Tot(A ⊗ B) ⟶ D` sends `a ⊗ l` to the value on `l` of the Hom section `z(a)` of degree `q = t + n`, with no sign.
- `curryHomEquiv_val_app_tensorComplexSection`: the same for the transpose `curryHomEquiv` of a morphism `f : A ⟶ SheafHom(B, D)` (the case `n = 0`).
- `cochainEvaluation_val_app_tensorComplexSection`: the evaluation morphism `Tot(SheafHom(B, D) ⊗ B) ⟶ D` sends `ξ ⊗ l` to `ξ(l)` (the case `f = 𝟙`).
- `tensorComplexSection_hom_ext`: two morphisms `Tot(A ⊗ B) ⟶ D` that agree on all `a ⊗ l`, in all degrees and over all objects, are equal.

The first formula is the local formula for the currying isomorphism of Tag 0A90, transported through the identification of global sections of the internal Hom complex with cochains, read object by object. The extensionality writes both morphisms as transposes, which `curryHomEquiv` allows since it is surjective, and compares the Hom sections by their values on restricted sections.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CochainEvaluationLocalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.eq_cochainEvaluation_of_val_app_tensorComplexSection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
