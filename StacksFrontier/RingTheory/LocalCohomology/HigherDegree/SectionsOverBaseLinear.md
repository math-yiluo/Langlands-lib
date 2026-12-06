# Linearity of global sections over the base

Module `StacksFrontier.RingTheory.LocalCohomology.HigherDegree.SectionsOverBaseLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X` with a morphism `f : X ⟶ Spec A`, `sectionsOverBase_linear` shows that `sectionsOverBase A f`, global sections with scalars restricted to `A`, is an `A`-linear functor: it carries `a • g` to `a •` the image of `g` for every map `g` of sheaves of modules. The `A`-linear structure on sheaves of modules is `Scheme.linearOfRingHom` along the structure map `baseScalars A f : A →+* Γ(X, ⊤)`, and the identity is checked on a global section by `Scheme.smul_val_app_top`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/HigherDegree/SectionsOverBaseLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
