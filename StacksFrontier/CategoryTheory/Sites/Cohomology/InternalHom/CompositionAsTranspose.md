# Composition of internal Homs as a transpose

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CompositionAsTranspose`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X : RingedSite.{u, u, u}`, with weak sheafification and `WEqualsLocallyBijective` for abelian groups, additivity of the tensor product of sheaves of modules in each variable, and total complexes of tensor products of complexes; let `K`, `L`, `M` be cochain complexes of `O`-modules and write `SheafHom` for the internal Hom complex.

- `doubleContraction`: the morphism `SheafHom(L, M) ⟶ SheafHom(SheafHom(K, L), SheafHom(K, M))` obtained by precomposing (`homMap`) with the cochain-level evaluation `cochainEvaluation : Tot(SheafHom(K, L) ⊗ K) ⟶ L` and then applying the inverse of the currying isomorphism `sheafHomTensorCurryIso` (Tag 0A90).
- `curryHomEquiv_doubleContraction`: the transpose of `doubleContraction` under `curryHomEquiv` is the composition morphism `compositionMap : Tot(SheafHom(L, M) ⊗ SheafHom(K, L)) ⟶ SheafHom(K, M)` (Tag 0A91), precomposed with the inverse of the comparison `tensorTotalIsoTensorComplex` of the two total tensor constructions. No hypothesis on `K`, `L`, `M` and no sign enter.

The two evaluation lemmas `applyHomSectionOver_curryHomEquiv_doubleContraction` and `applyHomSectionOver_compositionMap` compute each side on a homogeneous local pure tensor `β ⊗ γ` and then on a local section `x` of `K`: both give `β(γ(x))`, with no sign. The identity follows by extensionality on local pure tensors (`tensorComplexSection_hom_ext`) and on Hom sections (`homSection_ext`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CompositionAsTranspose.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
