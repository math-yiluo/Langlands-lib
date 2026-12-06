# Naturality of internal-Hom currying in all complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CurryingNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`sheafHomTensorCurryIso_natural` makes the isomorphism `SheafHom(K, SheafHom(L, M)) ≅ SheafHom(Tot(K ⊗_O L), M)` natural for `k : K' ⟶ K`, `l : L' ⟶ L`, `m : M ⟶ M'`, contravariantly in both source factors and covariantly in the target, for the functoriality `homMap` of the internal Hom complex. The complexes are of `O`-modules on a ringed site, under weak sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable, and existence of all total tensor complexes. The lemma `ι_tensorComplexMap` computes the effect of the tensor-complex map on each homogeneous summand; `tensorComplexMap_tensorComplexSection` gives its local pure-tensor formula. Checking the currying square on these tensors (`homSection_tensor_ext`) reduces both paths to evaluating on the two images of the local factors and then applying the target map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
