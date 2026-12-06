# Comparing pullback of an algebra sheaf with pullback of its underlying module

Module `StacksFrontier.AlgebraicGeometry.ModuleStalkTensor.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : T ⟶ S` be a morphism of schemes and A a sheaf of commutative 𝒪_S-algebras. The ring-theoretic pullback is the pushout of inverse image along the structure map. The map `adjointAlgebraMap` transposes the map into this algebra across the inverse-image/direct-image adjunction. The pushout square, transposed by the general lemma `homEquiv_sq`, proves that the transpose respects the structure morphism (`adjointAlgebraMap_structure`, and `adjointRingMap_structure` for the underlying sheaves of rings). Reading it on underlying modules gives `comparisonPushforward`; transposing again along the module pullback-pushforward adjunction gives `comparison` from module pullback of the underlying module to the underlying module of the algebra pullback.

The theorem `isQuasicoherent_of_isIso_comparison` says that when the starting algebra is quasi-coherent and this comparison is invertible, the pullback algebra is quasi-coherent. It uses preservation of quasi-coherence by module pullback. Invertibility of the comparison is a hypothesis; the quasi-coherence clause of Tag 01SA is not discharged here. No hypothesis is put on `g`, `S`, `T` or `A`. The module docstring also lists the commutation of restriction of scalars with direct image and the stalk formula for the inverse image of a sheaf of modules; the file holds neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleStalkTensor/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.ModuleStalkTensor.pushforward_restrictScalars_obj`, `Stacks.ModuleStalkTensor.restrictScalars_pushforward_obj`, `Stacks.ModuleStalkTensor.stalkPullbackModulesIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
