# The cochain-level tensor–Hom bijection

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CurryingHomEquiv`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For complexes `A`, `B`, `D` of `O`-modules on a ringed site, under weak sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable and existence of all total tensor complexes, `curryGlobalIso` passes the currying isomorphism `sheafHomTensorCurryIso` to global sections, as an isomorphism of universe-lifted Hom complexes `Hom^•(A, SheafHom(B, D)) ≅ Hom^•(Tot(A ⊗_O B), D)`; `curryGlobalIso_hom` records this definition. `curryCochainEquiv` and `curryCocycleEquiv` read the resulting equivalence on degree-`n` cochains and cocycles, and `curryCochainEquiv_delta` proves it commutes with the differential. Using degree-zero cocycles as chain maps gives the additive equivalence `curryHomAddEquiv` and the bijection `curryHomEquiv` between `A ⟶ SheafHom(B, D)` and `Tot(A ⊗_O B) ⟶ D`; `curryHomEquiv_f` gives its components.

`cochainEvaluation` is the transpose of the identity of `SheafHom(B, D)`, and `curryHomEquiv_symm_cochainEvaluation` sends it back to the identity. The currying comparison commutes with precomposition by `u : A' ⟶ A` (and `u ⊗ 1`), first at the global and cochain levels and then on chain maps (`curryHomEquiv_naturality_source`); the global step uses the naturality `sheafHomTensorCurryIso_natural` and the pasting lemma `paste_two_conjugations`. Taking the map to `SheafHom(B, D)` as the precomposition yields `curryHomEquiv_eq_tensor_evaluation`: the transpose of `f` is `f ⊗ 1` followed by `cochainEvaluation`. These comparisons concern the ordinary total tensor and internal Hom complexes.

The module docstring also lists the bijection in the pair shape used by the abstract transpose construction; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingHomEquiv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 16 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.curryCochainEquiv_apply`, `AlgebraicGeometry.RingedSite.curryHomEquivPair`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
