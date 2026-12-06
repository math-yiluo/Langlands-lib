# Tensor and module properties for glueing components

Module `StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingModuleProperties.MonoidalStructure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file has three public declarations; everything else in it is private.

- `FormalGlueing.LargeModuleMonoidalStructure A`: a structure bundling a monoidal and a symmetric structure on `ModuleCat.{max u w} A` for a commutative ring `A : Type u`, with isomorphisms `M ⊗ N ≅ M ⊗[A] N` and `𝟙_ ≅ ULift A` under which the tensor product of morphisms is `TensorProduct.map` and the braiding is `TensorProduct.comm`. It is stated because Mathlib puts the tensor product on `ModuleCat.{u} R` only when `R : Type u`.
- `FormalGlueing.genericProjection S f c` and `FormalGlueing.localProjection S f c i`: for an `R`-algebra `S`, a family `f : Fin r → R` and a `ModuleGlueingConstruction` `c`, the functors from the category of module glueing data to `S`-modules and to `R_{fᵢ}`-modules taking a datum to its generic module and to its `i`-th local module.

The private part builds the usual monoidal and symmetric structures on `ModuleCat.{max u w} R` (an instance of `LargeModuleMonoidalStructure`), makes extension of scalars a monoidal functor, transports braided structures along equivalences, and identifies the composites of the canonical functor with the two projections with extension of scalars. It also shows that, when `S` is flat over `R` and `R/(f) → S/(f)S` is bijective, `S × ∏ᵢ R_{fᵢ}` is faithfully flat over `R`; hence an `R`-module is finite, finitely presented, flat or projective as soon as its base changes to `S` and to every `R_{fᵢ}` are. Finally, a natural transformation between two composites of extensions of scalars is monoidal once it maps `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`; this is checked on nested pure tensors.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingModuleProperties/MonoidalStructure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 40 are kept. The 1 left out are not needed by the results for which the extract is made: `FormalGlueing.exists_braided_transport`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
