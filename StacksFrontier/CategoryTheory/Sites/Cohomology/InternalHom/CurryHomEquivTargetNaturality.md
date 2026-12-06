# Target naturality of the tensor–Hom bijection

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CurryHomEquivTargetNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For complexes `A`, `B`, `D`, `D'` of `O`-modules on a ringed site `X`, a chain map `v : D ⟶ D'` and `f : A ⟶ SheafHom(B, D)`, `curryHomEquiv_naturality_target` proves `curryHomEquiv X A B D' (f ≫ homMap X (𝟙 B) v) = curryHomEquiv X A B D f ≫ v`: the currying bijection `(A ⟶ SheafHom(B, D)) ≃ (Tot(A ⊗_O B) ⟶ D)` is natural in the target complex. The standing assumptions are those of the currying files: weak sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable, and existence of all total tensor complexes.

`sheafHomTensorCurryIso_natural_target` is the naturality `sheafHomTensorCurryIso_natural` of the internal Hom isomorphism at `𝟙 A`, `𝟙 B`, `v`, after a private lemma collapses the induced map of total tensor complexes to the identity. `curryGlobalIso_natural_target` carries this square to global sections by pasting two conjugation squares with `globalSectionsIso_homMap`, and `curryCochainEquiv_homComplexConj_target` reads it on degree-`n` cochains. The main theorem follows degreewise from `curryHomEquiv_f`, applied to the degree-zero cochain `Cochain.ofHom f`.

The module docstring speaks of private copies of a pasting lemma and of `globalSectionsComplexMap_comp` restated in this file; there are none, and the proofs use `paste_two_conjugations` and `globalSectionsComplexMap_comp` from `CurryingHomEquiv`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryHomEquivTargetNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
