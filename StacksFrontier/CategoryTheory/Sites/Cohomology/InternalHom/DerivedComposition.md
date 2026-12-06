# Composition of derived internal Homs

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedComposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file works on a ringed site whose sheaves of modules have a derived category. `kInjectiveModel`, `kInjectiveModelIso`, `exists_Q_map_eq_of_isKInjective` and `derivedSheafHomMap` (for a derived internal Hom datum `Hd`) need nothing more; everything else also assumes sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable, existence of all total tensor complexes and, from `derivedTensorMap` on, a derived tensor product datum `T`.

`derivedSheafHomMap` acts contravariantly in the source and covariantly in the target, while `derivedTensorMap` acts covariantly in both factors. Their identity and composition laws express the underlying bifunctoriality, and `derivedSheafHomMap_homComparison` relates `derivedSheafHomMap` to `homMap` through the K-injective model comparison. `homComplexDerivedComposition` applies the canonical map `T.toTensor` to the class of the ordinary tensor complex, then the class of the cochain composition map after comparing the two total tensor constructions; no K-flatness is assumed. Its naturality `homComplexDerivedComposition_natural` follows from the naturality of `toTensor` and of cochain composition.

For complexes `K`, `L`, `M` with `L`, `M` K-injective, `derivedCompositionOnKInjectiveModel` transports this map along the three internal-Hom comparison isomorphisms, giving `RSheafHom(L, M) ⊗^L RSheafHom(K, L) ⟶ RSheafHom(K, M)`. `derivedCompositionOnKInjectiveModel_natural` gives its functoriality in all three complexes at once, specialised to the source, the target and the middle complex. `derivedCompositionOnKInjectiveModel_transport` proves invariance under changing the representatives along chain maps whose classes are invertible, from those three specialisations.

For arbitrary objects, `kInjectiveModel` and `kInjectiveModelIso` provide chosen K-injective representatives, and `derivedSheafHomComposition` transfers the model map back. By `exists_Q_map_eq_of_isKInjective`, every morphism of the derived category into the class of a K-injective complex is the class of a chain map. With it and the transport theorem, `derivedSheafHomComposition_eq_onKInjectiveModel` recovers the direct construction whenever the two targets are already K-injective. The source and target naturality theorems and `derivedSheafHomComposition_dinatural_middle` follow by lifting the given morphism to the models and using the model statements. The middle map is inserted into either of the two Hom factors.

The module docstring also names the identification of the source on a K-flat resolution, the structure recording the data of Stacks 0A98, and its construction; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedComposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
