# The associativity constraint of the derived category against the map to the total tensor complex

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedAssociatorToTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X in `TopCat.{u}`, with `HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves on X, the sheaf tensor product additive in each variable and the total tensor complexes existing. For complexes A, B of 𝒪_X-modules, `derivedToTensorHom A B` is the canonical map t_{A,B} : Q(A) ⊗^L Q(B) ⟶ Q(A ⊗ B) of Tag 06YU from the derived tensor product to the class of the total tensor complex. The whiskerings ▷ and ◁ below are `derivedWhiskerRight` and `derivedWhiskerLeft`, the actions of the derived tensor bifunctor in its first and second variable.

## Main results

- `derivedAssociator_toTensor`: for arbitrary complexes A, B, D of 𝒪_X-modules, with no flatness hypothesis,
  (t_{A,B} ▷ Q(D)) ≫ t_{A⊗B,D} ≫ Q(α_{A,B,D}) = α_{Q(A),Q(B),Q(D)} ≫ (Q(A) ◁ t_{B,D}) ≫ t_{A,B⊗D},
  where α on the left is the associator of total tensor complexes and α on the right the associativity constraint `derivedAssociatorHom` of the monoidal structure of Tag 0FPT on D(𝒪_X).
- `derivedAssociator_toTensor_of_kFlat`: the same equation for K-flat A, B, D; it follows from `derivedAssociator_comparison` because on two K-flat complexes t is the K-flat comparison (`derivedToTensorHom_eq_comparisonHom`).
- `derivedToTensorHom_naturality`: t is natural in both complexes.
- `derivedAssociatorHom_naturality`, `complexAssociator_naturality`, `complexAssociatorHomSpace_naturality`: the associativity constraint of D(𝒪_X), the associator of total tensor complexes and its class in D(𝒪_X) are natural in all three variables.

## Proof

Each complex receives a map from a K-flat complex that becomes invertible in D(𝒪_X). The general case is deduced from the K-flat case by a descent lemma for associativity squares along such isomorphisms, imported from a file of diagram lemmas, using the naturality of t and of both associators.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedAssociatorToTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
