# Tor amplitude on a ringed space is local

Module `StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.LocalTorAmplitude`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, structure sheaf and modules lie in one universe, with a derived category D(𝒪_X) of any hom universe; the derived categories of its open subspaces are the standard ones (`HasDerivedCategory.standard`, a local instance). Restriction to an open U is `AlgebraicGeometry.RingedSpace.derivedRestrictModules X U` on D(𝒪_X) and `AlgebraicGeometry.RingedSpace.restrictComplex` on complexes.

## Main results

- `hasTorAmplitude_of_iSup_eq_top`: let (V_i) be a family of opens covering X, indexed by any type. If for every i the restriction E|_{V_i} has Tor amplitude in [a, b] on the open subspace V_i, then E has Tor amplitude in [a, b]. The interval is the same on every member and on X, and a ≤ b is not assumed.
- `exists_kFlat_representative`: every object of D(𝒪_X) is isomorphic to the image of a K-flat complex. It applies the K-flat resolution of complexes (Tag 06YS) to a complex representing the object.
- `derivedTensorRestrictIsoOfKFlatLeft`: for complexes K and L with K K-flat, an isomorphism (K ⊗^L L)|_U ≅ K|_U ⊗^L L|_U between the restriction of the derived tensor product `derTensor X` and the derived tensor product on U. Only the left argument is asked to be K-flat.
- `restrictSingleComplexIso`: for an 𝒪_X-module F, the restriction of the complex F[0] is isomorphic in D(𝒪_U) to (F|_U)[0].

## Proofs

The restriction isomorphism computes both derived tensor products by total tensor complexes through the `comparisonLeft` field of the derived tensor product, uses that restriction commutes with the total tensor complex, and that the restriction of a K-flat complex is K-flat (Tag 06YC). For the locality theorem, E is replaced by a K-flat K, so that for an 𝒪_X-module F each cohomology sheaf of K ⊗^L F[0] restricts on V_i to the corresponding cohomology sheaf of E|_{V_i} ⊗^L (F|_{V_i})[0], which the hypothesis kills; a module whose restrictions to the members of an open covering all vanish is zero.

## Watch for

The hypothesis is stated with the restriction `AlgebraicGeometry.RingedSpace.derivedRestrictModules`. By the module docstring, the library's second restriction functor, in namespace `AlgebraicGeometry.RingedSpace.PseudoCoherence`, agrees with it by `rfl` on modules and complexes, but its derived version only up to the instance it is built from.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/LocalTorAmplitude.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
