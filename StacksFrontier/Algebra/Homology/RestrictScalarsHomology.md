# Restriction of scalars commutes with cohomology

Module `StacksFrontier.Algebra.Homology.RestrictScalarsHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor `F` between preadditive categories that preserves homology, `mapHomologicalComplexHomologyIso` gives, for a homological complex `K` and a degree `q` at which `K` and its image under `F` both have homology, an isomorphism `((F.mapHomologicalComplex c).obj K).homology q ≅ F.obj (K.homology q)`. It is `ShortComplex.mapHomologyIso` applied to the short complex `K.sc q` that computes the homology in degree `q`.

For a ring homomorphism `φ : R →+* S` and an `ℕ`-indexed cochain complex `K` of `S`-modules, `restrictScalarsHomologyIso` specializes this to `ModuleCat.restrictScalars φ`: the homology of `K` read over `R` is the restriction of its homology over `S`. That restriction of scalars preserves homology is taken from the library's Čech cohomology development (`preservesHomology_restrictScalars`). The rings and the modules lie in one universe `u`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/RestrictScalarsHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
