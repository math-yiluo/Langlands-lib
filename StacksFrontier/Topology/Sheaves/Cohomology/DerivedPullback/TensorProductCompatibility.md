# Pullback of total tensor complexes on ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.TensorProductCompatibility`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces (`RingedSpace.{u, u}`) and f^* the pullback of sheaves of modules. The file transports the total tensor complex along f^*: for complexes K and L of 𝒪_Y-modules it constructs an isomorphism

f^*Tot(K ⊗_{𝒪_Y} L) ≅ Tot(f^*K ⊗_{𝒪_X} f^*L),

the complex-level isomorphism used in the proof of Tag 079U, assembled degreewise from the comparison of Tag 01CD.

## Main definitions and results

- `modulePullback_preservesColimitsOfSize_zero` and `modulePullback_preservesAntidiagonalCoproducts`: f^*, a left adjoint, preserves colimits indexed by small categories in `Type 0`, in particular the coproducts over an antidiagonal {(p, q) : p + q = n} that form the terms of a total complex over ℤ. These are stated as lemmas because instance search does not shrink the universe of colimit preservation.
- `pullbackTensorComplexIso`: given isomorphisms ε(A, B) : f^*(A ⊗_{𝒪_Y} B) ≅ f^*A ⊗_{𝒪_X} f^*B natural in A and in B (the hypotheses `hε₁` and `hε₂`), the isomorphism above, obtained from `CategoryTheory.Functor.mapBifunctorTotalIso`.
- `comparisonAppIso`: the comparison `Stacks.RingedSpace.comparisonNatTrans` of Tag 01CD at a pair of modules, as an isomorphism; its components are invertible by an instance. `comparisonAppIso_naturality_left` and `comparisonAppIso_naturality_right` are its naturality in each variable.
- `pullbackTensorComplexIsoOfIsIso`: `pullbackTensorComplexIso` with ε the comparison of Tag 01CD. It has no hypothesis.

The tensor products are the sheaf tensor product `Stacks.SheafOfModules.Tensor.sheafTensor` and the total tensor complex `tensorComplex`, with f^* written as `StacksDraft.KFlat.modulePullback f` (the same functor over a second spelling of the structure sheaf, equal by `rfl`) or as `Stacks.RingedSpace.pullbackFunctor f`.

## Watch for

The isomorphism is one of complexes; the file contains no statement in a derived category. The module docstring announces the K-flatness of the complexes computing both sides of Tag 079U, the computation of Lf^* on K-flat complexes and Tag 079U on K-flat representatives; none of these is in the file. The docstring of `pullbackTensorComplexIsoOfIsIso` speaks of invertibility of the components of the comparison as a remaining hypothesis; the statement has none, as that invertibility is an instance.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/TensorProductCompatibility.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 8 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackIsoOfKFlat`, `Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackTensorComplexIso`, `Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIsoOfKFlat`, `Stacks.Cohomology.DerivedPullbackTensor.kFlat_modulePullback_tensorComplex`, `Stacks.Cohomology.DerivedPullbackTensor.kFlat_tensorComplex`, `Stacks.Cohomology.DerivedPullbackTensor.kFlat_tensorComplex_modulePullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
